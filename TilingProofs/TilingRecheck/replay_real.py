"""Independent Lean kernel replay with a pinned external Mathlib environment.
Run from a completed TilingFamily or TilingAudit build, with the same search path.
The copied driver comes from PSR-68 and is licensed as documented in source/.
"""
from pathlib import Path
import os,re,sys,subprocess
root=Path.cwd()
mode=sys.argv[1]
assert mode in {'family','ported'}
obj=root/(mode+'436')
src=root/mode
source=Path(sys.argv[2] if len(sys.argv)>2 else 'source').resolve()
goal='Many' if mode=='family' else 'RealSquare'
goals=['RealAudit.all_admissible','Progression.distinct_real_tilings'] if mode=='family' else ['RealAudit.consecutive_real_squares']
assert '4.36.0' in subprocess.check_output(['lean','--version'],text=True)
base={'Init','Std','Mathlib.Algebra.Order.Archimedean.Real.Basic','Mathlib.Topology.Instances.Real.Lemmas','Mathlib.Topology.Order.OrderClosed','Mathlib.Order.Interval.Finset.Nat','Mathlib.Tactic.Linarith','Mathlib.Tactic.Ring'}
order=[]
def visit(name):
    if name in base or name in order: return
    assert name.isalnum()
    p=src/(name+'.lean')
    if not p.exists(): p=root/(name+'.lean')
    assert (obj/(name+'.olean')).exists(),name
    for dep in re.findall(r'^import +([A-Za-z0-9_.]+)',p.read_text(),re.M):
        visit(dep)
    order.append(name)
visit(goal)
code=(source/'src'/'ReplayProof.lean').read_text()
old='let base ← importModules #[{module := `Init}, {module := `Std}] {} 0'
new='let base ← importModules #['+', '.join('{module := `'+x+'}' for x in sorted(base))+'] {} 0'
assert old in code
code=code.replace(old,new)
old='imp.module == `Init || imp.module == `Std'
new='['+', '.join('`'+x for x in sorted(base))+'].contains imp.module'
assert old in code
code=code.replace(old,new)
code='/- PSR-68 driver adapted on 30 Dec 2026 to permit pinned Mathlib imports. See source/NOTICE. -/\n'+code
driver=root/('Replay'+goal+'.lean')
driver.write_text(code)
print('Base:',*sorted(base),flush=True)
print('Project modules',len(order),'goals',*goals,flush=True)
result=subprocess.run(['lean','-j1','-M','6800','--run',str(driver),str(obj),*order,'targets',*goals],
    env={**os.environ,'LEAN_PATH':os.environ['MATHLIB_LEAN_PATH'],'LEAN_NUM_THREADS':'1'})
raise SystemExit(result.returncode)
