# Generate an integer-area witness. Lean independently checks all three integers.
from pathlib import Path
from gmpy2 import mpz, isqrt, invert
path=Path(__file__).parent
t=180000
c=mpz(5)**t
d=(3*c+isqrt(12*c*c))//6+1
if d%5==0: d+=1
assert 12*d*d-12*c*d-c*c>0
x=mpz(2)
precision=1
while precision<t:
    precision=min(t,2*precision)
    mod=mpz(5)**precision
    x=x*(x*x+3)*((mod+1)//2)%mod
assert (x*x+1)%c==0
k0=1+24*d*((x-1)*invert(24*d,c)%c)
low=3*mpz(2)**999999
k=low+(k0-low)%(24*d*c)
assert k%(24*d)==1 and (k*k+1)%c==0
A=c*(k*k-1)//(12*d)
B=d*(k*k+1)//c
assert A%2==B%2==0
p=(B-A-k*k+1)//2
n=p+k*k-1
skip=p-1
w=k*(A+B)//2
assert 1<=skip<2**1600000
assert 2**2000000<=n<=2**2000002
assert 2**3000000<=w<=2**3000002
assert 6*w*w+skip*(skip+1)*(2*skip+1)==n*(n+1)*(2*n+1)
print("bit lengths",*[int(a.bit_length()) for a in [c,d,k,p,n,w]],flush=True)
def literal(t,limit=8192):
    if t.bit_length()<=limit: return '0x'+t.digits(16)
    b=t.bit_length()//2
    return '('+literal(t>>b)+' * 2^'+str(b)+' + '+literal(t% (mpz(1)<<b))+')'
with open(path/'Numbers.lean','w',encoding='utf8') as f:
    f.write("""import Std
/- Arithmetic certificate for a square and an interval of consecutive sizes. -/
namespace PSR.Example

structure Dimensions where
  cutoff : Nat
  last : Nat
  side : Nat
  positive : 1 ≤ cutoff
  short : cutoff < 2^1600000
  large : 2^2000000 ≤ last
  small : last ≤ 2^2000002
  lower : 2^3000000 ≤ side
  upper : side ≤ 2^3000002
  area : 6 * (side * side) + cutoff*(cutoff+1)*(2*cutoff+1) = last*(last+1)*(2*last+1)

set_option exponentiation.threshold 8000000
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

""")
    for name,v in [('lo',skip),('hi',n),('edge',w)]:
        f.write('private def '+name+' : Nat :=\n  '+literal(v)+'\n\n')
    f.write("""opaque witness : Dimensions :=
  ⟨lo,hi,edge,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

def skip := witness.cutoff
def n := witness.last
def w := witness.side
def h := witness.side
theorem skip_lt : skip < 2^1600000 := witness.short

end PSR.Example
""")

