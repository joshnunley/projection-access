from pathlib import Path
import concurrent.futures,hashlib,os
base=Path(os.environ['MATHLIB_PACKAGES'])
dest=Path(Path(os.environ["SLURM_JOB_ID"]+".path").read_text().strip())
def compare(args):
    p,q=args
    data=hashlib.sha256(p.read_bytes()).hexdigest()
    if data!=hashlib.sha256(q.read_bytes()).hexdigest(): raise ValueError(p)
    return data
for d in sorted(dest.iterdir()):
    if d.name=='dev': continue
    src=Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1' if d.name=='toolchain' else base/d.name/'.lake/build/lib/lean'
    paths=sorted(f for f in d.rglob('*') if f.is_file())
    with concurrent.futures.ThreadPoolExecutor(16) as pool:
        hashes=list(pool.map(compare,[(f,src/f.relative_to(d)) for f in paths]))
    print(d.name,len(paths),hashlib.sha256(''.join(hashes).encode()).hexdigest(),flush=True)
