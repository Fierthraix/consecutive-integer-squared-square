"""Check extreme family members against a direct sum-of-squares polynomial.
Run against the same source folder used by the audit or family build. The seed
file is taken from the current directory, or from checked/ if not yet generated.
"""
from pathlib import Path
import dimensions as fixed
import hashlib

seed=Path('Initial.lean')
if not seed.exists():
    seed=Path('checked/Initial.lean')
fixed.code=seed.read_text()
a,k,H,P,e,f=map(fixed.read,['a0','k0','h0','p0','e0','f0'])
assert a==fixed.a and k*k==fixed.n-fixed.a and k*H==fixed.w
def digest(x):
    return hashlib.sha256(x.to_bytes((x.bit_length()+7)//8,'big')).hexdigest()
def power_sum(x):
    return x*(x+1)*(2*x+1)//6
def member(i):
    K=k+P*i
    m=K*K
    c,d=fixed.c,fixed.d
    A,r1=divmod(c*(m-1),12*d)
    B,r2=divmod(d*(m+1),c)
    assert not r1 and not r2 and not A%2 and not B%2
    cutoff=(B-A-m-1)//2
    last=cutoff+m
    side=K*((A+B)//2)
    assert cutoff==a+e*i*(2*k+P*i) and side==K*(H+f*i*(2*k+P*i))
    assert power_sum(last)-power_sum(cutoff)==side*side
    assert 1<=cutoff<2**1600000 and 2**2000000<=last<=2**2000002
    assert 2**3000000<=side<=2**3000002
    print('index bit length',i.bit_length(),'side SHA-256',digest(side),'tile count SHA-256',digest(m),flush=True)
    return cutoff,last,side,m
prev=member(0)
for i in [1,2**150000]:
    cur=member(i)
    assert all(x<y for x,y in zip(prev,cur))
    prev=cur
print('All three members passed. Universal coverage and monotonicity are checked separately by Lean.')
