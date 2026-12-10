#!/usr/bin/env python3
"""Check or prepare the exact candidate overlay in a disposable upstream checkout.
This is source preparation only; it does not fetch, build, install or publish.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

PACKAGE = Path(__file__).resolve().parents[1]
PIN = "72fead102f663d5c7a407964a13dc0cf9d977207"
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--apply", action="store_true", help="Write only to a disposable clean checkout")
    args = parser.parse_args()
    repo = args.checkout.resolve()
    if git(repo, "rev-parse", "HEAD") != PIN:
        raise SystemExit("Incorrect upstream revision")
    if git(repo, "status", "--porcelain", "--untracked-files=normal"):
        raise SystemExit("Checkout is not clean; use a disposable clean clone")
    src = repo / "grh/src"
    if not (src / "Main.lean").is_file():
        raise SystemExit("Expected upstream readable edition")
    modules = json.loads((PACKAGE / "source/source-inventory.json").read_text())
    patches = json.loads((PACKAGE / "source/patch-inventory.json").read_text())
    if len(modules) != 50 or len(patches) != 3:
        raise SystemExit("Unexpected overlay inventory")
    for m in modules:
        f = PACKAGE / m["file"]
        if sha(f) != m["sha256"] or (src / f.name).exists():
            raise SystemExit(f"Source digest or existing target conflict: {f.name}")
    for p in patches:
        f = PACKAGE / p["patch"]
        if sha(f) != p["patch_sha256"] or sha(repo / p["target"]) != p["original_sha256"]:
            raise SystemExit(f"Patch digest or upstream source mismatch: {p['target']}")
        git(repo, "apply", "--check", str(f))
    lake = repo / "grh/lakefile.toml"
    original_config = lake.read_bytes()
    if b'name = "RPD"' in original_config:
        raise SystemExit("RPD library already present")
    print("SOURCE_PREFLIGHT_PASS: 50 source hashes, 3 original source hashes and patch checks")
    if not args.apply:
        print("Dry run only. No checkout changes.")
        return
    for p in patches:
        git(repo, "apply", str(PACKAGE / p["patch"]))
        if sha(repo / p["target"]) != p["replacement_sha256"]:
            raise SystemExit("Patched source digest mismatch; stop and inspect disposable clone")
    for m in modules:
        f = PACKAGE / m["file"]
        shutil.copyfile(f, src / f.name)
        if sha(src / f.name) != m["sha256"]:
            raise SystemExit("Copied source digest mismatch")
    roots = ", ".join(json.dumps(m["module"]) for m in modules)
    extra = '\n\n# RPD overlay library (candidate build configuration; not yet replayed).\n[[lean_lib]]\nname = "RPD"\nroots = [' + roots + ']\n'
    lake.write_bytes(original_config + extra.encode())
    print("OVERLAY_APPLIED: 50 modules, 3 patches, RPD Lake library configuration.")
    print("No Lean build performed; compare fresh build and audit against recorded evidence.")

if __name__ == "__main__":
    main()
