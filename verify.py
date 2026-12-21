"""Run the clean replay or audit archived results independently of Lean."""
from hashlib import sha256
from pathlib import Path
from subprocess import run, PIPE, STDOUT
from tempfile import TemporaryDirectory
import json
import os
import re
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
LEAN = ROOT / "lean"
VERSION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SOURCES = "evidence/sources.sha256"
RECORDS = "evidence/records.sha256"
LOG = "evidence/clean.log"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sources():
    return {p.as_posix() for p in Path("lean").iterdir() if p.is_file() and not p.name.startswith(".")} | {
        "verify.py", "tests/exact.py"}


def records():
    return {LOG, SOURCES, "README.md", "VERIFY.md", "PROOFS.md",
            "evidence/mirror.log", "evidence/mirror.py"}


def lines(names):
    for name in sorted(names):
        yield sha256(Path(name).read_bytes()).hexdigest()+"  "+name


def check_manifest(name, names):
    require(Path(name).read_text().splitlines() == list(lines(names)),
            "Digest or inventory mismatch in "+name)
    print("Digest inventory matches", name, len(names), flush=True)


def inventory():
    seq = (LEAN/"modules.txt").read_text().splitlines()
    require(len(set(seq)) == len(seq) and set(seq) == {p.name for p in LEAN.glob("*.lean")},
            "Lean inventory mismatch")
    require(all(re.fullmatch(r"[A-Za-z]+\.lean", name) for name in seq),
            "invalid module names")
    done, names = set(), []
    for name in seq:
        text = (LEAN/name).read_text()
        require(not re.search(r"(?m)^\s*(unsafe|opaque|axiom|constant|sorry|admit)\b", text),
                "unexpected declaration in "+name)
        for mod in re.findall(r"^import (\S+)$", text, re.M):
            require(mod.startswith("Mathlib.") or mod in done,
                    "unknown or out-of-order import "+mod)
        done.add(name[:-5])
        current = re.findall(r"^#print axioms (\S+)\s*$",text,re.M)
        require(current, "no declared reports in "+name)
        names.extend(current)
    require(len(set(names)) == len(names), "repeated axiom report")
    return seq, names


def audit(log):
    seq, names = inventory()
    final = f"PASS {len(seq)} modules and {len(names)} named standard-only reports."
    require(log.rstrip().endswith(final), "completion line missing")
    require("Lean (version 4.33.1," in log and ("commit "+VERSION) in log, "compiler mismatch")
    pins = json.loads((LEAN/"lake-manifest.json").read_text())["packages"]
    require(re.findall(r"^Pinned (\S+) (\S+)$",log,re.M) ==
            [(p["name"],p["rev"]) for p in pins], "dependency revision record")
    require("Verified nine dependency HEADs." in log, "dependency check missing")
    body, routes = log.rstrip()[:-len(final)].split("BEGIN ROUTES\n")
    require(routes.rstrip().endswith("Proof dependency routes passed.\nEND ROUTES"),
            "route audit missing")
    parts = re.split(r"(?m)^Checking ([A-Za-z]+\.lean)\n",body)
    require(parts[1::2] == seq, "unexpected compilation order")
    require(not re.search(r"warning:|error:|sorryAx", log), "compiler diagnostic")
    with TemporaryDirectory() as temp:
        def inspect():
            return run([sys.executable,"-B","inspect_reports.py",temp],cwd=LEAN,
                       stdout=PIPE,stderr=PIPE,text=True)
        for name, result in zip(seq, parts[2::2]):
            (Path(temp)/(name+".log")).write_text(result)
        clean = inspect()
        require(clean.returncode == 0 and clean.stdout.strip() == final,
                "invalid report "+clean.stderr)
        path = Path(temp)/"Pair.lean.log"
        original = path.read_text()
        for broken in (original.replace("propext","sorryAx",1),
                       original.replace("small_tilt","other",1),"", original+original):
            path.write_text(broken)
            require(inspect().returncode != 0, "damaged report accepted")
    print(final, flush=True)
    print("Rejected forbidden dependency, renamed, missing and duplicated reports.",flush=True)


def main():
    mode = sys.argv[1:]
    require(mode in ([], ["records"], ["tests"], ["source-list"], ["record-list"]),
            "Use python3 -B verify.py [records|tests|source-list|record-list]")
    if mode in (["source-list"],["record-list"]):
        print(*lines(sources() if mode == ["source-list"] else records()), sep="\n")
        return
    inventory()
    check_manifest(SOURCES,sources())
    if mode == ["records"]:
        check_manifest(RECORDS,records())
        log = Path(LOG).read_text()
        require("Exact diagnostics passed." in log and
                "Fresh Lean and exact checks passed." in log, "incomplete archived record")
        audit(log.split("BEGIN LEAN\n",1)[1].split("END LEAN\n",1)[0])
        print("Record audit only. No fresh proofs or examples.")
        return
    run([sys.executable,"-B","tests/exact.py"], check=True)
    if mode == ["tests"]:
        return
    env = dict(os.environ)
    env.pop("LEAN_PATH",None)
    if not env.get("MATHLIB_PACKAGES") and not (LEAN/".lake/packages/mathlib/.lake/build/lib/lean/Mathlib").is_dir():
        run(["lake","exe","cache","get"],cwd=LEAN,env=env,check=True)
    print("BEGIN LEAN",flush=True)
    result = run(["bash","check.sh"], cwd=LEAN,env=env,stdout=PIPE,stderr=STDOUT,text=True)
    print(result.stdout,end="",flush=True)
    result.check_returncode()
    print("END LEAN",flush=True)
    audit(result.stdout)
    check_manifest(SOURCES,sources())
    print("Fresh Lean and exact checks passed.",flush=True)


if __name__ == "__main__":
    main()
