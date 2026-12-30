"""Compile the 4.36 port, keeping source originals untouched."""
from pathlib import Path
import concurrent.futures as futures
import subprocess, os, re, sys

original = Path(sys.argv[1]).resolve()/'src'
root = Path(__file__).resolve().parent
source = root/'ported'
source.mkdir(exist_ok=True)
output = root/'ported436'
output.mkdir(exist_ok=True)
print(subprocess.check_output(['lean','--version'], text=True).strip(),flush=True)
assert '4.36.0' in subprocess.check_output(['lean','--version'],text=True)
modules = {}
for p in original.glob("*.lean"):
    if p.name=='ReplayProof.lean': continue
    data = p.read_bytes()
    if b"Nat.extendedGcd" in data:
        assert p.stem in ('Residues','BandProductFactors')
        data = b'import Compat436\n' + data
    dst = source/p.name
    if not dst.exists() or dst.read_bytes()!=data:
        dst.write_bytes(data)
(source/'Compat436.lean').write_bytes((root/'Compat436.lean').read_bytes())
def collect(name):
    if name in modules or name in {'Init','Std'}:
        return
    modules[name] = set(re.findall('^import +([A-Za-z0-9_]+)', (source/(name+'.lean')).read_text(encoding='utf-8'), re.M))-{'Init','Std'}
    for dep in modules[name]:
        collect(dep)
collect('SquareResult')
assert len(modules) == 190
def compile_one(name):
    out = output/(name+'.olean')
    run = subprocess.run(['lean','-j','1','-M','3200','-DwarningAsError=true','-o',str(out),name+'.lean'],cwd=source,
        env={**os.environ,'LEAN_PATH':str(output),'LEAN_NUM_THREADS':'1'},text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (output/(name+'.txt')).write_text(run.stdout,encoding='utf-8')
    if run.returncode:
        print('Error', name, run.stdout[:1200],flush=True)
    else:
        print('OK',name,flush=True)
    return run.returncode
built,failed = set(),set()
todo = set(modules)
active = {}
with futures.ThreadPoolExecutor(max_workers=2) as pool:
    while todo or active:
        for name in sorted(todo):
            if modules[name]<=built:
                active[pool.submit(compile_one,name)] = name
                todo.discard(name)
        if not active:
            break
        for future in futures.wait(active,return_when=futures.FIRST_COMPLETED).done:
            name = active.pop(future)
            (failed if future.result() else built).add(name)
print('Built',len(built),'Failed',sorted(failed),'Blocked',len(todo))
if failed or todo:
    raise SystemExit(1)
