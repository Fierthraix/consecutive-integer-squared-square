"""Extract a progression from a verified witness, with all facts rechecked in Lean."""
from dimensions import a,k,d,c,A,B
from pathlib import Path

P=24*d*c
e=12*d*d-c*c-12*c*d
f=c*c+12*d*d
H=(A+B)//2
assert 1 <= a < (1<<1599999)
assert 3*(1<<999999) <= k <= 25*(1<<999996)
assert (1<<2000000) <= H <= 3*(1<<1999999)
assert 1 <= P <= (1<<842000)
assert 0 < e <= (1<<430000)
assert 0 < f <= (1<<845000)
assert 12*H*H+1 == 3*(2*a+k*k+1)**2+k**4
assert 24*H*f == 6*(2*a+k*k+1)*(2*e+P)+2*k*k*P
assert 12*f*f == 3*(2*e+P)**2+P*P

def expr(x):
    if x.bit_length()<=16384:
        return hex(x)
    shift = (x.bit_length()+1)//2
    return '('+expr(x>>shift)+' * 2^'+str(shift)+' + '+expr(x% (1<<shift))+')'
fields={'a0':a,'k0':k,'h0':H,'p0':P,'e0':e,'f0':f}
out='''import Seed
namespace Progression
set_option exponentiation.threshold 8000000
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
'''
for name,x in fields.items():
    print(name,x.bit_length(),flush=True)
    out+='private def '+name+' : Nat :=\n  '+expr(x)+'\n'
out+='\nopaque initial : Seed :=\n  ⟨'+','.join(fields.keys())+',\n    '+', '.join(['by decide +kernel']*13)+'⟩\n\n#print axioms initial\nend Progression\n'
Path(__file__).with_name('Initial.lean').write_text(out,encoding='utf8')
