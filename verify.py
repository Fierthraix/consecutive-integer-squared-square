"""Rebuild the square-tiling proof and replay all logical declarations.
Use Python 3.10+ and the official Lean 4.37.1 release, with no external packages.
"""
from pathlib import Path
import hashlib, os, subprocess, sys, re, argparse, concurrent.futures
root=Path(__file__).resolve().parent
src=root/'src'
parser=argparse.ArgumentParser()
parser.add_argument('--jobs',type=int,default=2)
parser.add_argument('--out',type=Path,default=root/'build')
parser.add_argument('--replay-only',action='store_true',help='Replay existing objects (no build).')
args=parser.parse_args()
out=args.out.resolve()
obj=out/'obj'
logs=out/'logs'
obj.mkdir(parents=True,exist_ok=True)
logs.mkdir(parents=True,exist_ok=True)
os.chdir(src)
version=subprocess.check_output(['lean','--version'],text=True)
print(version,flush=True)
if 'version 4.37.1' not in version: raise SystemExit('Use Lean 4.37.1')
env=os.environ.copy()
env.update(LEAN_PATH=str(obj),LEAN_NUM_THREADS='1')
deps={}
order=[]
def visit(m):
    if m in deps:return
    p=src/(m+'.lean')
    deps[m]=[s for s in re.findall(r'^import +([A-Za-z0-9_.]+)',p.read_text(encoding='utf8'),re.M) if s not in ('Std','Init')]
    for d in deps[m]:visit(d)
    order.append(m)
visit('SquareResult')
if len(order)!=189:raise SystemExit('Unexpected dependency count')
for m in order:
    if any(order.index(d)>=order.index(m) for d in deps[m]):raise SystemExit('Import cycle')
def compile_one(m):
    with open(logs/(m+'.txt'),'w',encoding='utf8') as f:
        subprocess.run(['lean','-j','1','-M','3200','-DwarningAsError=true','-o',str(obj/(m+'.olean')),m+'.lean'],env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
    print('Built',m,flush=True)
if not args.replay_only:
    ready=set()
    pending=set(order)
    running={}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while running or pending:
            for m in sorted(pending):
                if set(deps[m])<=ready:
                    running[pool.submit(compile_one,m)]=m
                    pending.remove(m)
            if not running: raise SystemExit('Blocked dependency')
            for f in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
                f.result()
                ready.add(running.pop(f))
    print((logs/'SquareResult.txt').read_text(encoding='utf8'))
print('Replaying',len(order),'modules',flush=True)
with open(out/'replay.txt','w',encoding='utf8') as f:
    subprocess.run(['lean','-j','1','-M','5200','--run','ReplayProof.lean',str(obj),*order,
          'targets','PSR.Consecutive.placement','PSR.Consecutive.square_of_consecutive_squares'],
          env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
log=(out/'replay.txt').read_text(encoding='utf8')
for line in log.splitlines():
    if line.startswith(('Closure ','ReplayOK ')):print(line)
if 'ReplayOK files=189 goals=2' not in log:raise SystemExit('Incomplete replay')

