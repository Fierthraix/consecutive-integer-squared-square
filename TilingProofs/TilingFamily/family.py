"""Compile the parameterized 4.36 port, keeping source originals untouched."""
from pathlib import Path
from mirror import mirror
import concurrent.futures as futures
import subprocess, os, re, sys

original = Path(sys.argv[1]).resolve()/'src'
root = Path(__file__).resolve().parent
source = root/'family'
source.mkdir(exist_ok=True)
output = root/'family436'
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
    modules[p.stem]=data
modules['Compat436']=(root/'Compat436.lean').read_bytes()
inputs=modules
modules={}
def collect(name):
    if name in modules or name in {'Init','Std'}:
        return
    modules[name] = set(re.findall('^import +([A-Za-z0-9_]+)', inputs[name].decode('utf-8'), re.M))-{'Init','Std'}
    for dep in modules[name]:
        collect(dep)
collect('SquareResult')
assert len(modules) == 190
affected={'Numbers'}
while more:={d for d,deps in modules.items() if d not in affected and deps & affected}:
    affected.update(more)
built = set()
for name in modules:
    dst=source/(name+'.lean')
    data=inputs[name]
    if name=='Numbers':
        data=data.split(b'set_option exponentiation.threshold')[0].replace(b'structure Dimensions where',b'class Dimensions where')+b'variable [dim : Dimensions]\nabbrev witness := dim\n\ndef skip :='+data.rsplit(b'def skip :=',1)[1]
    elif name in affected:
        i=max(m.end() for m in re.finditer(rb'^import [^\n]*\n',data,re.M))
        data=data[:i]+b'\nvariable [dim : PSR.Example.Dimensions]\nset_option linter.unusedSectionVars false\n'+data[i:]
        for key in (b'@scale_product_lt ',b'@scale_room ',b'@product_from_primes '):
            data=data.replace(key,key+b'dim ')
        if name in ('WholeA','WholeB','WholeC'):
            data=mirror(data,original,name[-1])
        if name=='VerifiedTables':
            data=data.replace(b'  unfold Nat.Coprime',b'  rw [amountA_eq,amountB_eq,amountC_eq]\n  unfold Nat.Coprime')
    if not dst.exists() or dst.read_bytes()!=data:
        dst.write_bytes(data)
    elif '--resume' in sys.argv and (output/(name+'.olean')).exists():
        built.add(name)
while stale:={name for name in built if not modules[name]<=built}:
    built.difference_update(stale)
print('Reusing',len(built),'modules',flush=True)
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
failed=set()
todo = set(modules)-built
active = {}
with futures.ThreadPoolExecutor(max_workers=3) as pool:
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
