#!/usr/bin/env python3
# ---------------------------------------------------------------------------
#  Glance anchor resolver - no fixed build offsets
#
#  Sites are located from instruction patterns and structural anchors rather
#  than fixed addresses, and checked before anything is written.  A missing
#  or ambiguous anchor aborts with the rule name.
# ---------------------------------------------------------------------------
"""
Glance anchor resolver
======================

No fixed offsets.  Sites are resolved from the arm64 slice of the binary using
instruction-shape and structural anchors, plus ObjC metadata for field offsets.

Usage
-----
    python3 patcher.py --app <bundle> --dry-run
    python3 patcher.py --app <bundle>
    python3 patcher.py --app <bundle> --verify
    python3 patcher.py --app <bundle> --revert
    python3 patcher.py --app <bundle> --list
    ... --feed-url URL                 # point Sparkle at our own feed
    ... --sparkle-public-key BASE64    # replace SUPublicEDKey with our EdDSA key

--app is required (or set GLANCE_TARGET_APP).
For --verify the reference is the backup made by the previous run,
~/Library/Application Support/GlanceBackups/<ver>-<build>/
(override the root with GLANCE_BACKUP_ROOT).  Use --dry-run on a bundle to
inspect it without writing.
"""

import json
import os
import plistlib
import re
import shutil
import struct
import subprocess
import sys

BACKUP_ROOT = os.environ.get(
    "GLANCE_BACKUP_ROOT",
    os.path.expanduser("~/Library/Application Support/GlanceBackups"),
)
ARM64_CPU = 0x0100000C
SLICE_VA_BASE = 0x100000000          # arm64 slice starts at vmaddr 0x100000000
BACKUP_BINARY = "app-binary"
INFO_PLIST = "Contents/Info.plist"
MAX_APPCAST_URL = "https://127.0.0.1:1/appcast.xml"
LABEL_KEY = "Get %@ Pro"
LABEL_PLACEHOLDER = " "

NOP = 0xD503201F


class PatchError(Exception):
    pass


def u32(buf, off):
    return struct.unpack_from("<I", buf, off)[0]


def w2b(word):
    return struct.pack("<I", word)


# ---------------------------------------------------------------------------
# ARM64 instruction helpers (only the handful the rules need)
# ---------------------------------------------------------------------------

def mov_w(rd, imm16):
    return 0x52800000 | ((imm16 & 0xFFFF) << 5) | (rd & 31)


def mov_x_zero(rd):
    return 0xD2800000 | (rd & 31)


def ldrb_imm(rt, rn, imm):
    return 0x39400000 | ((imm & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)


def strb_imm(rt, rn, imm):
    return 0x39000000 | ((imm & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)


def is_ldrb_imm(word):
    return (word & 0xFFC00000) == 0x39400000


def is_strb_imm(word):
    return (word & 0xFFC00000) == 0x39000000


def is_bl(word):
    return (word & 0xFC000000) == 0x94000000


def is_b(word):
    return (word & 0xFC000000) == 0x14000000


def is_bcond(word):
    return (word & 0xFF000010) == 0x54000000


def is_tbz_tbnz(word):
    return (word & 0x7F000000) in (0x36000000, 0x37000000)


def enc_b(pc_va, target_va):
    delta = (target_va - pc_va) >> 2
    if delta < -(1 << 25) or delta >= (1 << 25):
        raise PatchError("branch target out of range")
    return 0x14000000 | (delta & 0x03FFFFFF)


def bl_target(word, pc_va):
    imm = word & 0x03FFFFFF
    if imm & 0x02000000:
        imm -= 0x04000000
    return pc_va + (imm << 2)


def adrp_target(word, pc_va):
    if (word & 0x9F000000) != 0x90000000:
        raise PatchError("not an ADRP")
    immlo = (word >> 29) & 3
    immhi = (word >> 5) & 0x7FFFF
    imm = (immhi << 2) | immlo
    if imm & (1 << 20):
        imm -= (1 << 21)
    return (pc_va & ~0xFFF) + (imm << 12)


def find_aligned(text, needle):
    """All 4-aligned offsets of needle in text."""
    out = []
    i = text.find(needle)
    while i >= 0:
        if i % 4 == 0:
            out.append(i)
        i = text.find(needle, i + 1)
    return out


# ---------------------------------------------------------------------------
# Mach-O / app helpers
# ---------------------------------------------------------------------------

def unpack_arm64_slice(data):
    """Return (slice_bytes, slice_file_offset) for the arm64 slice."""
    if len(data) < 32:
        raise PatchError("file too small to be a Mach-O binary")
    magic = struct.unpack_from(">I", data, 0)[0]
    if magic in (0xCAFEBABE, 0xCAFEBABF):
        is64 = magic == 0xCAFEBABF
        count = struct.unpack_from(">I", data, 4)[0]
        for i in range(min(count, 16)):
            base = 8 + (32 if is64 else 20) * i
            cputype = struct.unpack_from(">I", data, base)[0]
            if cputype == ARM64_CPU:
                if is64:
                    off, size = struct.unpack_from(">QQ", data, base + 16)
                else:
                    off, size = struct.unpack_from(">II", data, base + 8)
                return data[off:off + size], off
        raise PatchError("no arm64 slice in the universal binary")
    # thin binary
    cputype = struct.unpack_from("<I", data, 4)[0]
    if cputype != ARM64_CPU:
        raise PatchError("thin binary is not arm64")
    return data, 0


class MachO:
    def __init__(self, path):
        self.path = path
        with open(path, "rb") as fh:
            self.raw = fh.read()
        self.slice, self.slice_file_off = unpack_arm64_slice(self.raw)
        self.text_off, self.text_size, self.text_va = self._find_text()
        self.sections = self._sections()
        self.text = self.slice[self.text_off:self.text_off + self.text_size]
        self.va_base = self.text_va - self.text_off
        if self.va_base != SLICE_VA_BASE:
            raise PatchError("unexpected Mach-O image base 0x%X" % self.va_base)

    def _sections(self):
        sl = self.slice
        out = []
        ncmds = struct.unpack_from("<I", sl, 16)[0]
        p = 32
        for _ in range(ncmds):
            cmd, cmdsize = struct.unpack_from("<II", sl, p)
            if cmd == 0x19:  # LC_SEGMENT_64
                nsects = struct.unpack_from("<I", sl, p + 64)[0]
                q = p + 72
                for _ in range(nsects):
                    sectname = sl[q:q + 16].split(b"\0")[0].decode("ascii", "replace")
                    segname = sl[q + 16:q + 32].split(b"\0")[0].decode("ascii", "replace")
                    addr, size = struct.unpack_from("<QQ", sl, q + 32)
                    off = struct.unpack_from("<I", sl, q + 48)[0]
                    out.append((segname, sectname, addr, size, off))
                    q += 80
            p += cmdsize
        return out

    def _find_text(self):
        sl = self.slice
        if len(sl) < 32 or struct.unpack_from("<I", sl, 0)[0] != 0xFEEDFACF:
            raise PatchError("arm64 slice is not a 64-bit Mach-O")
        ncmds = struct.unpack_from("<I", sl, 16)[0]
        p = 32
        for _ in range(ncmds):
            cmd, cmdsize = struct.unpack_from("<II", sl, p)
            if cmd == 0x19:  # LC_SEGMENT_64
                nsects = struct.unpack_from("<I", sl, p + 64)[0]
                q = p + 72
                for _ in range(nsects):
                    sectname = sl[q:q + 16].split(b"\0")[0]
                    if sectname == b"__text":
                        addr, size = struct.unpack_from("<QQ", sl, q + 32)
                        off = struct.unpack_from("<I", sl, q + 48)[0]
                        return off, size, addr
                    q += 80
            p += cmdsize
        raise PatchError("no __TEXT,__text section in arm64 slice")

    def va(self, slice_off):
        return self.va_base + slice_off

    def resolve_slice(self, off):
        """slice-relative offset -> slice bytes offset"""
        return off


def app_version(app):
    try:
        with open(os.path.join(app, INFO_PLIST), "rb") as fh:
            info = plistlib.load(fh)
    except OSError as exc:
        raise PatchError("cannot read %s: %s" % (INFO_PLIST, exc))
    return (str(info.get("CFBundleShortVersionString", "?")),
            str(info.get("CFBundleVersion", "?")))


def backup_path(version, build):
    return os.path.join(BACKUP_ROOT, "%s-%s" % (version, build))


def binary_path(app):
    """Resolve the app's main executable from CFBundleExecutable."""
    try:
        with open(os.path.join(app, INFO_PLIST), "rb") as fh:
            info = plistlib.load(fh)
    except OSError as exc:
        raise PatchError("cannot read %s: %s" % (INFO_PLIST, exc))
    exe = info.get("CFBundleExecutable")
    if not exe:
        raise PatchError("Info.plist has no CFBundleExecutable")
    return os.path.join(app, "Contents", "MacOS", exe)


def objc_classes_ivars(binary_path):
    """Parse `otool -arch arm64 -ov` and return {class_name: {ivar: offset}}."""
    res = subprocess.run(["otool", "-arch", "arm64", "-ov", binary_path],
                         capture_output=True, text=True)
    if res.returncode != 0:
        raise PatchError("otool failed on %s: %s" % (binary_path, res.stderr.strip()))
    classes = {}
    current = None
    pending = None
    for line in res.stdout.splitlines():
        m = re.match(r"^        name\s+0x[0-9a-fA-F]+\s+(\S+)$", line)
        if m:
            current = m.group(1)
            classes.setdefault(current, {})
            pending = None
            continue
        if current is None:
            continue
        m = re.match(r"^            offset\s+0x[0-9a-fA-F]+\s+(\d+)$", line)
        if m:
            pending = int(m.group(1))
            continue
        m = re.match(r"^            name\s+0x[0-9a-fA-F]+\s+(\S+)$", line)
        if m and pending is not None:
            classes[current][m.group(1)] = pending
            pending = None
    return classes


def settings_field_offsets(binary_path):
    wanted = ("_refreshProPaneSignal", "_pro", "_proDisabled",
              "_proExclamation", "_proClock", "_proExpired")
    classes = objc_classes_ivars(binary_path)
    matches = [(name, iv) for name, iv in classes.items() if all(w in iv for w in wanted)]
    if not matches:
        raise PatchError("Settings ivars not found in ObjC metadata")
    if len(matches) > 1:
        raise PatchError("multiple classes carry the Settings ivars: %s"
                         % ", ".join(name for name, _ in matches))
    ivars = matches[0][1]
    f = {
        "refresh": ivars["_refreshProPaneSignal"],
        "pro": ivars["_pro"],
        "proDisabled": ivars["_proDisabled"],
        "warn": (ivars["_proExclamation"], ivars["_proClock"], ivars["_proExpired"]),
    }
    if f["proDisabled"] != f["pro"] + 1:
        raise PatchError("unexpected Settings ivar order: pro=%d proDisabled=%d"
                         % (f["pro"], f["proDisabled"]))
    if sorted(f["warn"]) != [f["proDisabled"] + 1, f["proDisabled"] + 2, f["proDisabled"] + 3] \
            and not (len(set(f["warn"])) == 3 and max(f["warn"]) - min(f["warn"]) == 2):
        raise PatchError("unexpected warning ivar offsets: %s" % (f["warn"],))
    return f


# ---------------------------------------------------------------------------
# Site resolver
# ---------------------------------------------------------------------------

class Site:
    __slots__ = ("off", "old", "new", "label", "group")

    def __init__(self, off, old, new, label, group):
        self.off = off          # slice-relative byte offset
        self.old = bytes(old)
        self.new = bytes(new)
        self.label = label
        self.group = group


class Resolver:
    def __init__(self, macho, fields):
        self.m = macho
        self.text = macho.text
        self.toff = macho.text_off
        self.tsize = macho.text_size
        self.fields = fields
        self.sites = []
        self.verdict_off = None

    # -- utilities ---------------------------------------------------------
    def add(self, text_rel_off, old, new, label, group):
        off = self.toff + text_rel_off
        self.sites.append(Site(off, old, new, label, group))

    def expect_one(self, hits, rule):
        if not hits:
            raise PatchError("%s: anchor not found (compiler or code changed)" % rule)
        if len(hits) > 1:
            raise PatchError("%s: anchor matched %d candidates (ambiguous)" % (rule, len(hits)))
        return hits[0]

    # -- rule: entry point -------------------------------------------------
    def resolve_verdict(self):
        rule = "entry point"
        pro = bytes.fromhex(
            "ff0302d1fa6703a9f85f04a9f65705a9f44f06a9fd7b07a9fdc30191")
        hits = find_aligned(self.text, pro)
        good = []
        for h in hits:
            w = self.text[h:h + 0x60]
            if (bytes.fromhex("28fc7ed3") in w
                    and bytes.fromhex("76fc7ed3") in w
                    and bytes.fromhex("1f0d00f1") in w):
                good.append(h)
        h = self.expect_one(good, rule)
        old = self.text[h:h + 8]
        new = bytes.fromhex("20008052c0035fd6")   # mov w0,#1 ; ret
        self.verdict_off = self.toff + h
        self.add(h, old, new, "entry point -> 1", "entry")
        return h

    # -- rule: menu state --------------------------------------------------
    def resolve_menu_state(self):
        rule = "menu state"
        if self.verdict_off is None:
            raise PatchError("%s: entry point offset not resolved yet" % rule)
        deq_rel = self.verdict_off - self.toff
        cands = []
        for o in range(0, self.tsize - 12, 4):
            w = u32(self.text, o)
            # tbz wR, #0, pc+12 ; mov wR, #0 ; b ...
            if (w & 0x7F000000) != 0x36000000:       # TBZ (32-bit)
                continue
            if ((w >> 19) & 0x3F) != 0:              # bit 0
                continue
            if ((w >> 5) & 0x3FFF) != 3:             # target = pc + 12
                continue
            reg = w & 31
            if u32(self.text, o + 4) != (0x52800000 | reg):   # mov wR,#0
                continue
            if not is_b(u32(self.text, o + 8)):
                continue
            near_deq = False
            for k in range(max(0, o - 0x60), o, 4):
                wk = u32(self.text, k)
                if is_bl(wk):
                    imm = wk & 0x03FFFFFF
                    if imm & 0x02000000:
                        imm -= 0x04000000
                    if k + (imm << 2) == deq_rel:
                        near_deq = True
                        break
            if near_deq:
                cands.append(o)
        o = self.expect_one(cands, rule)
        old = self.text[o:o + 4]
        new = w2b(0x14000003)                        # b pc+12
        self.add(o, old, new,
                 "menu state: keep active comparison branch", "menu")
        return o

    # -- rule: setters -----------------------------------------------------
    def resolve_setters(self):
        rule = "setter rules"
        pro5 = bytes.fromhex("ff8301d1f65703a9f44f04a9fd7b05a9fd430191")
        f = self.fields
        roles = {f["pro"]: "pro", f["proDisabled"]: "proDisabled"}
        for off in f["warn"]:
            roles[off] = "warn"
        wanted = set(roles)
        found = {}
        for o in range(0, self.tsize - 40, 4):
            if self.text[o:o + 20] != pro5:
                continue
            if u32(self.text, o + 20) != 0x12000015:          # and w21,w0,#1
                continue
            w1 = u32(self.text, o + 24)
            if not is_ldrb_imm(w1) or (w1 & 31) != 8 or ((w1 >> 5) & 31) != 20:
                continue
            imm = (w1 >> 10) & 0xFFF
            if imm not in wanted:
                continue
            if u32(self.text, o + 28) != 0x6B0802BF:          # cmp w21,w8
                continue
            if not is_bcond(u32(self.text, o + 32)):
                continue
            found.setdefault(imm, []).append(o)
        for imm in sorted(wanted):
            o = self.expect_one(found.get(imm, []), "%s (field 0x%X)" % (rule, imm))
            role = roles[imm]
            if role == "pro":
                old = self.text[o + 20:o + 24]
                new = w2b(mov_w(21, 1))                        # mov w21,#1
                self.add(o + 20, old, new, "setter A -> 1", "fields")
            elif role == "proDisabled":
                old = self.text[o + 20:o + 24]
                new = w2b(mov_w(21, 0))                        # mov w21,#0
                self.add(o + 20, old, new, "setter B -> 0", "fields")
            else:
                # the store at the end of the function is retargeted to zero
                store = None
                for k in range(o + 36, min(o + 0x300, self.tsize), 4):
                    w = u32(self.text, k)
                    if w == strb_imm(21, 20, imm):
                        store = k
                        break
                    # do not run into the next function prologue
                    if self.text[k:k + 16] == pro5:
                        break
                if store is None:
                    raise PatchError("%s: warning setter store for field 0x%X not found" % (rule, imm))
                old = self.text[store:store + 4]
                new = w2b((u32(self.text, store) & ~0x1F) | 31)  # strb wzr,[x20,#imm]
                self.add(store, old, new, "setter C (0x%X) -> 0" % imm, "fields")

    # -- rule: closures ----------------------------------------------------
    def resolve_closures(self):
        rule = "closure rules"
        f = self.fields
        roles = {f["pro"]: "pro", f["proDisabled"]: "proDisabled"}
        for off in f["warn"]:
            roles[off] = "warn"
        wanted = set(roles)
        found = {}
        for o in range(0, self.tsize - 16, 4):
            if u32(self.text, o) != 0xF9400A88:               # ldr x8,[x20,#0x10]
                continue
            if u32(self.text, o + 4) != 0x39406289:           # ldrb w9,[x20,#0x18]
                continue
            w = u32(self.text, o + 8)
            if not is_strb_imm(w) or (w & 31) != 9 or ((w >> 5) & 31) != 8:
                continue
            if u32(self.text, o + 12) != 0xD65F03C0:          # ret
                continue
            imm = (w >> 10) & 0xFFF
            if imm not in wanted:
                continue
            found.setdefault(imm, []).append(o)
        for imm in sorted(wanted):
            o = self.expect_one(found.get(imm, []), "%s (field 0x%X)" % (rule, imm))
            role = roles[imm]
            if role == "pro":
                old = self.text[o + 4:o + 8]
                new = w2b(mov_w(9, 1))
                self.add(o + 4, old, new, "closure A -> 1", "fields")
            elif role == "proDisabled":
                old = self.text[o + 4:o + 8]
                new = w2b(mov_w(9, 0))
                self.add(o + 4, old, new, "closure B -> 0", "fields")
            else:
                old = self.text[o + 8:o + 12]
                new = w2b((u32(self.text, o + 8) & ~0x1F) | 31)
                self.add(o + 8, old, new, "closure C (0x%X) -> 0" % imm, "fields")

    # -- rule: init store --------------------------------------------------
    def resolve_init_store(self):
        rule = "init store"
        f = self.fields
        pro_off, dis_off = f["pro"], f["proDisabled"]
        hits = []
        for o in range(0, self.tsize - 20, 4):
            if u32(self.text, o) != mov_w(21, 1):
                continue
            if u32(self.text, o + 4) != strb_imm(21, 20, pro_off):
                continue
            if not is_bl(u32(self.text, o + 8)):
                continue
            if u32(self.text, o + 12) != 0x12000008:          # and w8,w0,#1
                continue
            if u32(self.text, o + 16) != strb_imm(8, 20, dis_off):
                continue
            hits.append(o + 16)
        h = self.expect_one(hits, rule)
        old = self.text[h:h + 4]
        new = w2b((u32(self.text, h) & ~0x1F) | 31)           # strb wzr
        self.add(h, old, new,
                 "store A -> 0", "fields")

    # -- rule: bulk store --------------------------------------------------
    def resolve_warnbulk(self):
        rule = "bulk store"
        pat = bytes.fromhex("89ff60d3090900791c0100b988ff70d348df05395fe30539")
        hits = find_aligned(self.text, pat)
        h = self.expect_one(hits, rule)
        # fixed instruction inside the matched window
        old = self.text[h + 8:h + 12]
        if u32(self.text, h + 8) != 0xB900011C:
            raise PatchError("%s: unexpected instruction at anchor" % rule)
        new = w2b(0xB900011F)                                 # str wzr,[x8]
        self.add(h + 8, old, new, "store B -> 0", "fields")

    # -- rule: reads -------------------------------------------------------
    def resolve_badges(self):
        rule = "read rules"
        warn = set(self.fields["warn"])
        hits = {}
        for o in range(0, self.tsize - 20, 4):
            w = u32(self.text, o)
            if not is_ldrb_imm(w):
                continue
            if (w & 31) != 20 or ((w >> 5) & 31) != 21:
                continue
            imm = (w >> 10) & 0xFFF
            if imm not in warn:
                continue
            for k in range(1, 5):
                if u32(self.text, o + 4 * k) == 0x7100069F:   # cmp w20,#1
                    hits.setdefault(imm, []).append(o)
                    break
        for imm in sorted(warn):
            o = self.expect_one(hits.get(imm, []), "%s (field 0x%X)" % (rule, imm))
            old = self.text[o:o + 4]
            new = w2b(mov_w(20, 0))
            self.add(o, old, new, "read A (0x%X) -> 0" % imm, "fields")

    # -- rule: controls ----------------------------------------------------
    def _find_selector_stub(self, selector_name):
        """Find the objc_msgSend stub for a selector by its selector string.

        The selector reference points at the cstring in __cstring; arm64
        binaries use chained fixups, so the stored 64-bit word is not a plain
        VA (low 36 bits are the image offset, the rest is fixup metadata).
        We accept both plain pointers and chained-fixup rebases.
        """
        sl = self.m.slice
        needle = selector_name.encode() + b"\0"
        cstr_off = sl.find(needle)
        if cstr_off < 0:
            raise PatchError("selector string %r not found" % selector_name)
        if sl.find(needle, cstr_off + 1) >= 0:
            raise PatchError("selector string %r occurs more than once" % selector_name)
        cstr_va = self.m.va(cstr_off)
        # Find 8-byte slots that point at cstr_va (plain or chained rebase).
        slots_va = set()
        low = struct.pack("<I", cstr_off & 0xFFFFFFFF)
        i = sl.find(low)
        while i >= 0:
            slot = i - (i % 8)
            if slot % 8 == 0 and slot + 8 <= len(sl):
                raw = struct.unpack_from("<Q", sl, slot)[0]
                if raw == cstr_va or (raw & ((1 << 36) - 1)) == (cstr_off & ((1 << 36) - 1)):
                    slots_va.add(self.m.va(slot))
            i = sl.find(low, i + 1)
        if not slots_va:
            raise PatchError("no selector-reference slot for %r" % selector_name)
        # Scan stub sections for adrp x1; ldr x1,[x1,#imm] -> slot.
        stub = None
        for segname, sectname, addr, size, off in self.m.sections:
            if sectname not in ("__stubs", "__objc_stubs"):
                continue
            for o in range(off, off + size - 8, 4):
                w0 = u32(sl, o)
                if (w0 & 0x9F00001F) != 0x90000001:      # adrp x1, ...
                    continue
                w1 = u32(sl, o + 4)
                if (w1 & 0xFFC00000) != 0xF9400000:      # ldr x1, [x1, #imm]
                    continue
                if (w1 & 31) != 1 or ((w1 >> 5) & 31) != 1:
                    continue
                target = adrp_target(w0, SLICE_VA_BASE + o) + (((w1 >> 10) & 0xFFF) * 8)
                if target not in slots_va:
                    continue
                w2 = u32(sl, o + 8)
                if (w2 & 0x9F00001F) != 0x90000010:      # adrp x16, ...
                    continue
                stub = o
                break
            if stub is not None:
                break
        if stub is None:
            raise PatchError("outbound selector stub for %r not found" % selector_name)
        return stub

    def resolve_sliders(self):
        rule = "control rules"
        stub = self._find_selector_stub("setEnabled:")
        stub_va = self.m.va(stub)
        call_sites = set()
        for o in range(0, self.tsize - 4, 4):
            w = u32(self.text, o)
            if is_bl(w) and bl_target(w, self.m.va(self.toff + o)) == stub_va:
                call_sites.add(o)
        if not call_sites:
            raise PatchError("%s: no calls to the setEnabled: stub found" % rule)
        hits = []
        for o in range(0, self.tsize - 16, 4):
            w = u32(self.text, o)
            # bic w2, wA, wB  (32-bit, shifted register, N=1, Rd=2, no shift)
            if (w & 0xFFE0FC1F) != 0x0A200002:
                continue
            # must feed a call to setEnabled: within the next 3 instructions
            target_call = None
            for k in range(1, 4):
                if o + 4 * k in call_sites:
                    target_call = o + 4 * k
                    break
            if target_call is None:
                continue
            # and be derived from the flag load (+0x30 ldrb) nearby
            near_flag = False
            for k in range(1, 11):
                prev = o - 4 * k
                if prev < 0:
                    break
                wp = u32(self.text, prev)
                if is_ldrb_imm(wp) and ((wp >> 10) & 0xFFF) == 0x30 and ((wp >> 5) & 31) != 31:
                    near_flag = True
                    break
            if near_flag:
                hits.append(o)
        if not hits:
            raise PatchError("%s: no matching bic w2 sites found" % rule)
        for o in sorted(hits):
            old = self.text[o:o + 4]
            new = w2b(mov_w(2, 1))                            # mov w2,#1
            self.add(o, old, new, "control A -> 1", "controls")

    # -- rule: region ------------------------------------------------------
    def resolve_pane(self):
        rule = "region rule"
        pro = bytes.fromhex(
            "fc6fbaa9fa6701a9f85f02a9f65703a9f44f04a9fd7b05a9"
            "fd430191ff8306d1f3030091f50300aa")
        start = self.expect_one(find_aligned(self.text, pro), rule)
        # Relative offsets inside the body are identical in 5.3.3 and 5.4.1;
        # if a future build changes it, re-derive them from the block layout.
        # rel offset from body start, expected original bytes, new bytes, label
        sites = [
            (0x480, "56290036", "1f2003d5", "region: entry 1 -> nop"),
            (0x564, "fc0300aa", "3c0080d2", "region: branch 1 -> 1"),
            (0x834, "fc0300aa", "3c0080d2", "region: branch 2 -> 1"),
            (0x850, "dc0a0037", "1f2003d5", "region: entry 2 -> nop"),
            (0x9a4, "bc0a0036", "55000014", "region: branch 4 -> active"),
            (0xd90, "367b00b4", "8a020014", "region: entry 3 -> target block"),
            (0xdb0, "d2030014", "82020014", "region: entry 4 -> target block"),
            (0x10ac, "dc0e0037", "c3010014", "region: entry 5 -> target block"),
            (0x1200, "3c040036", "6e010014", "region: branch 5 -> target block"),
            (0x1a2c, "fc0f0037", "1f2003d5", "region: entry 6 -> nop"),
            (0x1b80, "5c050036", "1f2003d5", "region: entry 7 -> nop"),
        ]
        for rel, old_hex, new_hex, label in sites:
            o = start + rel
            cur = self.text[o:o + 4]
            if cur != bytes.fromhex(old_hex):
                raise PatchError(
                    "%s: layout drift at +0x%X (%s): expected %s, found %s"
                    % (rule, rel, label, old_hex, cur.hex()))
            self.add(o, bytes.fromhex(old_hex), bytes.fromhex(new_hex), label, "pane")
        # sanity: the entry helper must be called several times from this body
        if self.verdict_off is None:
            raise PatchError("%s: entry helper offset not resolved yet" % rule)
        verdict_va = self.m.va(self.verdict_off)
        verdict_calls = 0
        for rel in range(0, min(0x2160, self.tsize - start), 4):
            w = u32(self.text, start + rel)
            if is_bl(w) and bl_target(w, self.m.va(self.toff + start + rel)) == verdict_va:
                verdict_calls += 1
        if verdict_calls < 10:
            raise PatchError("%s: only %d helper calls in body (expected >= 10)"
                             % (rule, verdict_calls))

    # -- rule: layout ------------------------------------------------------
    def resolve_capsule(self):
        rule = "layout rule"
        pat = bytes.fromhex(
            "e40300aae50301aaa8c301d12007e8d2010080520206e8d203008052")
        hits = find_aligned(self.text, pat)
        if not hits:
            raise PatchError("%s: anchor not found" % rule)
        # Two identical layout blocks exist in __text; the intended one is
        # the first in both 5.3.3 and 5.4.1.
        h = hits[0]
        self.add(h + 12, bytes.fromhex("2007e8d2"), w2b(mov_x_zero(0)),
                 "layout: width 25.0 -> 0", "layout")
        self.add(h + 20, bytes.fromhex("0206e8d2"), w2b(mov_x_zero(2)),
                 "layout: height 16.0 -> 0", "layout")

    # -- rule: string literal ----------------------------------------------
    def resolve_sentry(self):
        rule = "Sentry DSN"
        pat = re.compile(rb"https://[0-9a-fA-F]{32}@o[0-9]+\.ingest\.sentry\.io/[0-9]+")
        matches = list(pat.finditer(self.m.slice))
        if not matches:
            print("  note     : no Sentry DSN literal found - skipping (crash reporting already off?)")
            return
        if len(matches) > 1:
            raise PatchError("%s: %d DSN literals found (ambiguous)" % (rule, len(matches)))
        m = matches[0]
        old = m.group(0)
        new = b"\0" * len(old)
        self.sites.append(Site(m.start(), old, new,
                               "Sentry DSN -> empty (crash reporting off)", "sentry"))

    # ---------------------------------------------------------------------
    def resolve_all(self):
        verdict_off = self.resolve_verdict()
        self.resolve_menu_state()
        self.resolve_setters()
        self.resolve_closures()
        self.resolve_init_store()
        self.resolve_warnbulk()
        self.resolve_badges()
        self.resolve_sliders()
        self.resolve_pane()
        self.resolve_capsule()
        self.resolve_sentry()
        # sort by offset for stable output; caller may group
        self.sites.sort(key=lambda s: s.off)
        return self.sites


# ---------------------------------------------------------------------------
# Info.plist / l10n helpers
# ---------------------------------------------------------------------------

def appcast_state(app):
    try:
        with open(os.path.join(app, INFO_PLIST), "rb") as fh:
            info = plistlib.load(fh)
        return info.get("SUFeedURL"), info.get("SUPublicEDKey")
    except OSError:
        return None, None


def neutralize_appcast(app, feed_url=MAX_APPCAST_URL, public_key=None):
    """Point Sparkle at feed_url (default: closed loopback port) and optionally
    replace SUPublicEDKey with our own EdDSA public key."""
    path = os.path.join(app, INFO_PLIST)
    with open(path, "rb") as fh:
        raw = fh.read()
    fmt = plistlib.FMT_BINARY if raw.startswith(b"bplist") else plistlib.FMT_XML
    info = plistlib.loads(raw)
    cur = info.get("SUFeedURL")
    if cur is None:
        print("  SUFeedURL not present - skipping appcast edit")
        return False
    if cur == feed_url and (public_key is None or info.get("SUPublicEDKey") == public_key):
        print("  plist    done                         Sparkle SUFeedURL -> %s (already set)" % feed_url)
        return False
    info["SUFeedURL"] = feed_url
    if public_key is not None:
        info["SUPublicEDKey"] = public_key
    with open(path, "wb") as fh:
        plistlib.dump(info, fh, fmt=fmt)
    print("  plist    updated                      Sparkle SUFeedURL %s -> %s" % (cur, feed_url))
    return True


def strings_files(app):
    res = os.path.join(app, "Contents", "Resources")
    out = []
    try:
        names = sorted(os.listdir(res))
    except OSError:
        return out
    for name in names:
        if name.endswith(".lproj"):
            path = os.path.join(res, name, "Localizable.strings")
            if os.path.exists(path):
                out.append(path)
    return out


def strings_value(path, key):
    res = subprocess.run(["plutil", "-convert", "json", "-o", "-", path],
                         capture_output=True)
    if res.returncode != 0:
        return None
    try:
        return json.loads(res.stdout.decode("utf-8", "replace")).get(key)
    except ValueError:
        return None


def label_state(app):
    state = []
    for path in strings_files(app):
        state.append((path, strings_value(path, LABEL_KEY)))
    return state


def set_label_placeholder(app, version, build, write=True):
    state = label_state(app)
    if not state:
        return state, 0
    pending = [(path, value) for path, value in state if value != LABEL_PLACEHOLDER]
    if write and pending:
        bak_dir = os.path.join(backup_path(version, build), "l10n")
        os.makedirs(bak_dir, exist_ok=True)
        for path, value in pending:
            lproj = os.path.basename(os.path.dirname(path))
            dst = os.path.join(bak_dir, lproj + ".strings")
            if not os.path.exists(dst):
                shutil.copy2(path, dst)
            action = "-replace" if value is not None else "-insert"
            res = subprocess.run(["plutil", action, LABEL_KEY,
                                  "-string", LABEL_PLACEHOLDER, path],
                                 capture_output=True, text=True)
            if res.returncode != 0:
                raise PatchError("plutil %s failed on %s: %s"
                                 % (action, path, res.stderr.strip()))
    return state, len(pending)


def restore_label(app, version, build):
    bak_dir = os.path.join(backup_path(version, build), "l10n")
    if not os.path.isdir(bak_dir):
        return 0
    restored = 0
    for path in strings_files(app):
        lproj = os.path.basename(os.path.dirname(path))
        src = os.path.join(bak_dir, lproj + ".strings")
        if os.path.exists(src):
            shutil.copy2(src, path)
            restored += 1
    return restored


def ensure_backup(app, version, build):
    dst_dir = backup_path(version, build)
    os.makedirs(dst_dir, exist_ok=True)
    src_paths = ((binary_path(app), BACKUP_BINARY),
                 (os.path.join(app, INFO_PLIST), "Info.plist"))
    for src_path, name in src_paths:
        dst = os.path.join(dst_dir, name)
        if os.path.exists(dst):
            continue
        with open(src_path, "rb") as src, open(dst, "wb") as dst_fh:
            dst_fh.write(src.read())
    print("backup   : %s" % dst_dir)
    return dst_dir


def app_running(app):
    exe = os.path.basename(binary_path(app))
    res = subprocess.run(["pgrep", "-f", "MacOS/%s$" % re.escape(exe)],
                         capture_output=True, text=True)
    return bool(res.stdout.strip())


def sign(app):
    subprocess.run(["xattr", "-cr", app], check=False,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    res = subprocess.run(["codesign", "-f", "-s", "-", app],
                         capture_output=True, text=True)
    if res.returncode != 0:
        raise PatchError("codesign failed:\n" + res.stderr.strip())


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def read_binary(app):
    return binary_path(app)


def resolve_for_app(app):
    """Resolve all sites against the pristine binary inside app."""
    bin_path = read_binary(app)
    m = MachO(bin_path)
    fields = settings_field_offsets(bin_path)
    r = Resolver(m, fields)
    sites = r.resolve_all()
    return m, fields, sites


def main():
    args = sys.argv[1:]

    def arg_value(name):
        if name not in args:
            return None
        i = args.index(name)
        if i + 1 >= len(args):
            raise PatchError("%s needs a value" % name)
        return args[i + 1]

    mode = "patch"
    if "--dry-run" in args:
        mode = "dry-run"
    elif "--verify" in args:
        mode = "verify"
    elif "--revert" in args:
        mode = "revert"
    elif "--list" in args:
        mode = "list"
    keep_label = "--keep-label" in args
    app = arg_value("--app") or os.environ.get("GLANCE_TARGET_APP")
    feed_url = arg_value("--feed-url") or MAX_APPCAST_URL
    sparkle_key = arg_value("--sparkle-public-key")
    if not app:
        raise PatchError("--app is required (or set GLANCE_TARGET_APP)")
    if not os.path.isdir(app):
        raise PatchError("%s not found" % app)

    try:
        version, build = app_version(app)
        print("target   : %s" % app)
        print("version  : %s (%s)" % (version, build))

        if mode == "revert":
            bak_dir = backup_path(version, build)
            bak = os.path.join(bak_dir, BACKUP_BINARY)
            if not os.path.exists(bak):
                raise PatchError("no backup at %s" % bak)
            with open(bak, "rb") as fh:
                original = fh.read()
            with open(read_binary(app), "wb") as fh:
                fh.write(original)
            bak_info = os.path.join(bak_dir, "Info.plist")
            if os.path.exists(bak_info):
                with open(bak_info, "rb") as src, \
                        open(os.path.join(app, INFO_PLIST), "wb") as dst:
                    dst.write(src.read())
            restored = restore_label(app, version, build)
            sign(app)
            print("reverted : original binary + Info.plist restored and re-signed")
            if restored:
                print("           %d localisation file(s) restored" % restored)
            return

        if mode in ("verify", "list"):
            # Resolve against the backup when we have one; a modified binary
            # no longer contains the original anchor instructions.
            bak_dir = backup_path(version, build)
            ref_path = read_binary(app)
            ref_file = os.path.join(bak_dir, BACKUP_BINARY)
            used_backup = os.path.exists(ref_file)
            if used_backup:
                ref_path = ref_file
            m_ref = MachO(ref_path)
            fields = settings_field_offsets(ref_path)
            sites = Resolver(m_ref, fields).resolve_all()
            if mode == "list":
                for s in sites:
                    print("0x%08X  %-24s -> %-24s %s"
                          % (s.off, s.old.hex(), s.new.hex(), s.label))
                return
            m_cur = MachO(read_binary(app))
            print("slice    : arm64 at file offset 0x%X" % m_cur.slice_file_off)
            if used_backup:
                print("reference: pristine backup (%s)" % ref_file)
            ok = True
            done = todo = 0
            for s in sites:
                cur = m_cur.slice[s.off:s.off + len(s.new)]
                if cur == s.new:
                    state = "done"
                    done += 1
                elif cur == s.old:
                    state = "todo"
                    todo += 1
                else:
                    state = "UNEXPECTED (%s)" % cur.hex()
                    ok = False
                print("  0x%08X  %-28s %s" % (s.off, state, s.label))
            feed, pubkey = appcast_state(app)
            feed_ok = (feed == feed_url) and (sparkle_key is None or pubkey == sparkle_key)
            print("  plist    %-28s Sparkle SUFeedURL (%s)"
                  % ("done" if feed_ok else "todo", feed))
            state, pending = set_label_placeholder(app, version, build, write=False)
            if state:
                print("  l10n     %-28s label (%d locales, %d pending)"
                      % ("done" if pending == 0 else "todo", len(state), pending))
            print("summary  : %d done, %d todo" % (done, todo))
            if not ok:
                raise PatchError("current binary does not match the expected state")
            return

        # apply / dry-run / list need a pristine resolvable binary
        m, fields, sites = resolve_for_app(app)
        print("slice    : arm64 at file offset 0x%X" % m.slice_file_off)
        print("fields   : offsets resolved")
        if mode == "list":
            for s in sites:
                print("0x%08X  %-24s -> %-24s %s"
                      % (s.off, s.old.hex(), s.new.hex(), s.label))
            return

        # All resolved site bytes must still be pristine before touching the file.
        for s in sites:
            cur = m.slice[s.off:s.off + len(s.old)]
            if cur != s.old:
                raise PatchError("site 0x%08X (%s) is not pristine: expected %s, found %s"
                                 % (s.off, s.label, s.old.hex(), cur.hex()))
        print("sites    : %d locations resolved" % len(sites))
        for s in sites:
            print("  0x%08X  %-28s %s" % (s.off, "todo", s.label))

        feed, pubkey = appcast_state(app)
        feed_ok = (feed == feed_url) and (sparkle_key is None or pubkey == sparkle_key)
        print("  plist    %-28s Sparkle SUFeedURL (%s)"
              % ("done" if feed_ok else "todo", feed))
        state, pending = set_label_placeholder(app, version, build, write=False)
        if state:
            if keep_label:
                print("  l10n     %-28s label kept (%d locales)" % ("skipped", len(state)))
            else:
                print("  l10n     %-28s label (%d locales, %d pending)"
                      % ("done" if pending == 0 else "todo", len(state), pending))

        if mode == "list":
            return
        if mode == "dry-run":
            print("dry-run  : no change written")
            return

        ensure_backup(app, version, build)
        if app_running(app):
            print("WARNING  : the app is running - quit it before continuing")
        data = bytearray(m.raw)
        base = m.slice_file_off
        for s in sites:
            data[base + s.off:base + s.off + len(s.new)] = s.new
        with open(read_binary(app), "wb") as fh:
            fh.write(data)
        neutralize_appcast(app, feed_url=feed_url, public_key=sparkle_key)
        if not keep_label:
            set_label_placeholder(app, version, build, write=True)
        sign(app)
        print("done     : ad-hoc signature, no entitlements; relaunch the app")
    except PatchError as exc:
        print("ERROR    : %s" % exc, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
