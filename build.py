#!/usr/bin/env python3
"""Build a macOS application DMG and Sparkle appcast from an upstream release.

Fetches the upstream DMG (or uses --dmg), runs the anchor-based resolver to
apply the local modifications, points Sparkle at our own appcast with our own
EdDSA public key, re-signs the bundle recursively, packages the DMG, and writes
a signed appcast.

Usage:
    ./build.py --upstream owner/repo
    ./build.py --upstream owner/repo --version 1.2.3
    ./build.py --dmg /path/to/input.dmg

The Ed25519 private key is never stored in the repo: it is created on first use
under ~/Library/Application Support/Glance/ (or supplied via
SPARKLE_ED_PRIVATE_KEY / SPARKLE_ED_KEY_FILE).
"""
import argparse
import hashlib
import json
import os
import plistlib
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import appcast  # noqa: E402
import keys  # noqa: E402

RESOLVER = ROOT / "patcher.py"
DEFAULT_UPSTREAM = os.environ.get("UPSTREAM_REPO", "")
DEFAULT_FEED_URL = os.environ.get("GLANCE_FEED_URL", "http://127.0.0.1:8765/appcast.xml")


def die(message):
    raise SystemExit("ERROR: %s" % message)


def run(cmd, *, env=None, check=True, quiet=False):
    res = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if res.returncode != 0 and check:
        sys.stderr.write(res.stdout or "")
        sys.stderr.write(res.stderr or "")
        die("command failed (%d): %s" % (res.returncode, " ".join(str(c) for c in cmd)))
    if not quiet and res.stdout:
        print(res.stdout, end="")
    return res


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _gh_available():
    return shutil.which("gh") is not None


def github_release(upstream, version=None):
    """Return the release JSON (tag_name, assets, html_url...)."""
    if not upstream:
        die("--upstream is required when no --dmg is given")
    if version:
        tag = version if version.startswith("v") else "v" + version
        api_path = "repos/%s/releases/tags/%s" % (upstream, tag)
    else:
        api_path = "repos/%s/releases/latest" % upstream
    if _gh_available():
        res = subprocess.run(["gh", "api", api_path], capture_output=True, text=True)
        if res.returncode == 0:
            return json.loads(res.stdout)
        # fall through to unauthenticated API if gh fails (e.g. not logged in)
    req = urllib.request.Request("https://api.github.com/" + api_path,
                                 headers={"Accept": "application/vnd.github+json",
                                          "User-Agent": "glance-build"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def download_dmg(upstream, release, dest_dir):
    assets = [a for a in release.get("assets", []) if a.get("name", "").endswith(".dmg")]
    if len(assets) != 1:
        die("release %s has %d .dmg assets (expected 1)" % (release.get("tag_name"), len(assets)))
    asset = assets[0]
    dest_dir = Path(dest_dir)
    dest_dir.mkdir(parents=True, exist_ok=True)
    dest = dest_dir / asset["name"]
    expected = (asset.get("digest") or "").removeprefix("sha256:")
    if dest.exists():
        if expected and digest(dest) != expected:
            die("existing %s does not match GitHub digest" % dest)
        return dest
    tag = release["tag_name"]
    tmp = dest.with_suffix(".dmg.part")
    if _gh_available():
        res = subprocess.run(["gh", "release", "download", tag, "--repo", upstream,
                              "--pattern", asset["name"], "--dir", str(dest_dir), "--clobber"],
                             capture_output=True, text=True)
        if res.returncode != 0:
            die("gh release download failed: %s" % (res.stderr or res.stdout).strip())
    else:
        url = asset["browser_download_url"]
        req = urllib.request.Request(url, headers={"User-Agent": "glance-build"})
        with urllib.request.urlopen(req, timeout=180) as resp, open(tmp, "wb") as fh:
            shutil.copyfileobj(resp, fh)
        tmp.replace(dest)
    if expected and digest(dest) != expected:
        die("downloaded DMG sha256 does not match GitHub digest")
    return dest


def extract_app(dmg, work):
    mount = work / "mnt"
    mount.mkdir()
    subprocess.run(["hdiutil", "attach", "-nobrowse", "-readonly", "-mountpoint", str(mount), str(dmg)],
                   check=True, capture_output=True)
    try:
        apps = list(mount.glob("*.app"))
        if len(apps) != 1:
            die("expected one .app in %s, found %d" % (dmg, len(apps)))
        app = work / apps[0].name
        run(["ditto", str(apps[0]), str(app)], quiet=True)
        return app
    finally:
        subprocess.run(["hdiutil", "detach", str(mount), "-quiet"], check=False, capture_output=True)


def read_plist(app):
    path = app / "Contents" / "Info.plist"
    with open(path, "rb") as fh:
        raw = fh.read()
    fmt = plistlib.FMT_BINARY if raw.startswith(b"bplist") else plistlib.FMT_XML
    return plistlib.loads(raw), fmt, path


def write_plist(info, fmt, path):
    with open(path, "wb") as fh:
        plistlib.dump(info, fh, fmt=fmt, sort_keys=False)


def sign_recursive(app, identity, keychain=None):
    """Re-sign nested code first, then the app, with hardened runtime off."""
    command = ["codesign", "--force", "--sign", identity, "--options", "0",
               "--preserve-metadata=entitlements"]
    if keychain:
        command += ["--keychain", keychain]

    def is_code(path):
        res = subprocess.run(["file", "-b", str(path)], capture_output=True, text=True)
        return "Mach-O" in (res.stdout or "")

    nested = []
    for root, dirs, files in os.walk(app / "Contents"):
        for name in files:
            path = Path(root) / name
            if path.is_file() and is_code(path):
                nested.append(path)
        for name in dirs:
            path = Path(root) / name
            if path.suffix in (".app", ".xpc", ".framework") or name.endswith(".dylib"):
                nested.append(path)
    nested.sort(key=lambda p: (len(p.parts), str(p)), reverse=True)
    for path in nested:
        run([*command, str(path)], quiet=True)
    run([*command, str(app)], quiet=True)
    run(["codesign", "--verify", "--deep", "--strict", str(app)], quiet=True)


def apply_sites(app, feed_url, public_key, backup_root):
    env = os.environ.copy()
    env["GLANCE_BACKUP_ROOT"] = str(backup_root)
    res = run([sys.executable, str(RESOLVER), "--app", str(app),
               "--feed-url", feed_url, "--sparkle-public-key", public_key],
              env=env, check=False, quiet=True)
    if res.returncode != 0:
        sys.stderr.write(res.stdout or "")
        sys.stderr.write(res.stderr or "")
        die("resolver failed")
    # Verify the output against the backup reference.
    ver = run([sys.executable, str(RESOLVER), "--app", str(app), "--verify",
               "--feed-url", feed_url, "--sparkle-public-key", public_key],
              env=env, check=False, quiet=True)
    text = (ver.stdout or "") + (ver.stderr or "")
    if ver.returncode != 0 or " 0 todo" not in text or "UNEXPECTED" in text:
        sys.stderr.write(text)
        die("output app failed --verify")
    return res.stdout or ""


def derive_download_url(feed_url, filename, base_url=None, download_url=None):
    if download_url:
        return download_url
    if base_url:
        return base_url.rstrip("/") + "/" + filename
    from urllib.parse import urlsplit, urlunsplit
    parts = urlsplit(feed_url)
    if parts.scheme not in ("http", "https"):
        die("cannot derive download URL from feed URL %r; pass --base-url or --download-url" % feed_url)
    directory = parts.path.rsplit("/", 1)[0] if "/" in parts.path else ""
    base = urlunsplit((parts.scheme, parts.netloc, directory, "", ""))
    return base.rstrip("/") + "/" + filename


def build(*, upstream=DEFAULT_UPSTREAM, version=None, dmg=None, out_dir=None,
          feed_url=DEFAULT_FEED_URL, base_url=None, download_url=None,
          identity=None, keychain=None, key_file=None, bundle_id=None,
          keep_app_dir=None):
    out_dir = Path(out_dir) if out_dir else ROOT / "dist"
    out_dir.mkdir(parents=True, exist_ok=True)
    key_pem, key_path = keys.load_or_create_key(key_file)
    public_key = keys.public_key_b64(key_pem)

    work = Path(tempfile.mkdtemp(prefix="glance-build-"))
    release = None
    try:
        if dmg is not None:
            dmg_path = Path(dmg).resolve()
            if not dmg_path.is_file():
                die("no such DMG: %s" % dmg_path)
            print("using DMG : %s" % dmg_path)
        else:
            release = github_release(upstream, version)
            tag = release.get("tag_name", "")
            short = tag.lstrip("vV")
            dmg_path = download_dmg(upstream, release, ROOT / "releases" / short)
            print("release   : %s" % tag)

        print("sha256    : %s" % digest(dmg_path))
        app = extract_app(dmg_path, work)
        info, fmt, info_path = read_plist(app)
        short_version = str(info.get("CFBundleShortVersionString", "?"))
        build_number = str(info.get("CFBundleVersion", "?"))
        min_system = str(info.get("LSMinimumSystemVersion", "26.3"))
        if version:
            want = version.lstrip("vV")
            if short_version != want:
                die("DMG contains version %s, expected %s" % (short_version, want))
        if bundle_id:
            info["CFBundleIdentifier"] = bundle_id
            write_plist(info, fmt, info_path)
        print("building  : %s (%s)" % (short_version, build_number))

        out = apply_sites(app, feed_url, public_key, work / "backup")
        for line in out.splitlines():
            if line.startswith(("sites", "fields", "done", "plist", "l10n")):
                print(line)

        if identity:
            sign_recursive(app, identity, keychain)
            print("signed by : %s" % identity)
        else:
            # Keep nested Sparkle helpers on the same signing identity as the
            # app so Sparkle's XPC validation accepts the host.
            sign_recursive(app, "-", None)
            print("signed    : ad-hoc (nested Sparkle helpers + app, verified)")

        dmg_name = "Glance-%s.dmg" % short_version
        dmg_out = out_dir / dmg_name
        stage = work / "stage"
        stage.mkdir()
        run(["ditto", str(app), str(stage / app.name)], quiet=True)
        (stage / "Applications").symlink_to("/Applications")
        dmg_tmp = work / dmg_name
        run(["hdiutil", "create", "-quiet", "-volname", "Glance %s" % short_version,
             "-srcfolder", str(stage), "-format", "UDZO", "-ov", str(dmg_tmp)], quiet=True)
        shutil.move(str(dmg_tmp), str(dmg_out))
        print("built DMG : %s (%d bytes, sha256 %s)" % (dmg_out, dmg_out.stat().st_size, digest(dmg_out)))

        dl_url = derive_download_url(feed_url, dmg_name, base_url, download_url)
        appcast.write_appcast(
            out_dir / "appcast.xml",
            short_version=short_version,
            build=build_number,
            dmg_path=dmg_out,
            download_url=dl_url,
            key_pem=key_pem,
            minimum_system_version=min_system,
            release_notes_url=None,
            channel_link="",
        )
        manifest = {
            "short_version": short_version,
            "build": build_number,
            "bundle_id": str(info.get("CFBundleIdentifier")),
            "dmg_name": dmg_name,
            "dmg_sha256": digest(dmg_out),
            "dmg_size": dmg_out.stat().st_size,
            "download_url": dl_url,
            "feed_url": feed_url,
            "public_key": public_key,
            "identity": identity or "ad-hoc",
            "tag": release.get("tag_name") if release else None,
        }
        (out_dir / "latest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        print("appcast   : %s" % (out_dir / "appcast.xml"))
        print("feed URL  : %s" % feed_url)
        print("SUPublicEDKey: %s" % public_key)
        if keep_app_dir:
            keep = Path(keep_app_dir)
            keep.mkdir(parents=True, exist_ok=True)
            target = keep / app.name
            if target.exists():
                shutil.rmtree(target)
            run(["ditto", str(app), str(target)], quiet=True)
            manifest["kept_app"] = str(target)
        return manifest
    finally:
        shutil.rmtree(work, ignore_errors=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--upstream", default=DEFAULT_UPSTREAM, help="upstream owner/repo")
    parser.add_argument("--version", help="release version, e.g. 1.2.3 (also download that tag)")
    parser.add_argument("--dmg", type=Path, help="use this local DMG instead of downloading a release")
    parser.add_argument("--out", type=Path, default=ROOT / "dist", help="output directory (default ./dist)")
    parser.add_argument("--feed-url", default=DEFAULT_FEED_URL, help="Sparkle feed URL embedded in the app")
    parser.add_argument("--base-url", help="base URL for the appcast enclosure (DMG served alongside)")
    parser.add_argument("--download-url", help="explicit appcast enclosure URL for the DMG")
    parser.add_argument("--identity", default=os.environ.get("SIGN_IDENTITY"),
                        help="codesign identity (default: $SIGN_IDENTITY, else ad-hoc)")
    parser.add_argument("--keychain", default=os.environ.get("SIGN_KEYCHAIN"))
    parser.add_argument("--key-file", type=Path, help="Ed25519 private key PEM path")
    parser.add_argument("--bundle-id", help="override CFBundleIdentifier (test builds only)")
    parser.add_argument("--keep-app-dir", type=Path, help="also copy the built app here (for local installers)")
    args = parser.parse_args()
    if sys.platform != "darwin":
        die("macOS only")
    if args.dmg is None and not args.upstream:
        die("--upstream is required when no --dmg is given")
    build(upstream=args.upstream, version=args.version, dmg=args.dmg, out_dir=args.out,
          feed_url=args.feed_url, base_url=args.base_url, download_url=args.download_url,
          identity=args.identity, keychain=args.keychain, key_file=args.key_file,
          bundle_id=args.bundle_id, keep_app_dir=args.keep_app_dir)


if __name__ == "__main__":
    main()
