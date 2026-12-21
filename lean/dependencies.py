"""Check pinned source revisions before the direct Lean replay."""
import json
import os
from pathlib import Path
import subprocess
import sys


def require(ok, message):
    if not ok:
        sys.exit(message)


def check():
    root = Path(__file__).resolve().parent
    packages = Path(os.environ.get("MATHLIB_PACKAGES", root/".lake"/"packages")).resolve()
    pins = json.loads((root/"lake-manifest.json").read_text())["packages"]
    require(len({p["name"] for p in pins}) == len(pins) == 9, "Dependency count mismatch")
    require((root/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
            "Unexpected toolchain declaration")
    for p in pins:
        name = p["name"]
        repo = packages/name
        require(p["type"] == "git" and (repo/".git").exists(), "Missing git checkout of "+name)
        cmd = ["git", "--no-optional-locks", "-C", str(repo)]
        rev = subprocess.check_output(cmd+["rev-parse", "HEAD"],text=True).strip()
        require(rev == p["rev"], "Wrong source revision of "+name)
        print("Pinned", name, rev, flush=True)
    print("Verified nine dependency HEADs.",flush=True)


if __name__ == "__main__":
    check()
