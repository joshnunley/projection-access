"""Check declared reports for name, inventory and allowed Lean dependencies."""
import re
import sys
from pathlib import Path

names = Path("modules.txt").read_text().splitlines()
if len(set(names)) != len(names) or sorted(names) != sorted(p.name for p in Path('.').glob('*.lean')):
    sys.exit("Module list disagrees with Lean directory")
total = 0
for name in names:
    src = Path(name).read_text()
    want = re.findall(r"^#print axioms (\S+)\s*$",src,re.M)
    if not want or len(want) != len(set(want)):
        sys.exit(f"Missing or repeated declaration in {name}")
    raw = (Path(sys.argv[1])/(name+".log")).read_text()
    rx = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
    seen = rx.findall(raw)
    if rx.sub('',raw).strip() or [n for n,_ in seen] != want:
        sys.exit(f"Unexpected output or incomplete reports in {name}")
    for n,deps in seen:
        bad = {i.strip() for i in deps.split(',')} - {"propext", "Classical.choice", "Quot.sound"}
        if bad:
            sys.exit(f"Unexpected dependency for {n}: {bad}")
    total += len(seen)
print(f"PASS {len(names)} modules and {total} named standard-only reports.")
