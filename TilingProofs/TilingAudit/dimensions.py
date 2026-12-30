"""Independent numeric audit. Python 3.10+ standard library only.
Pass the intended proof tree as an argument. No source code is executed.
"""
import hashlib
import math
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Run without the flag disabling assertions")
source = Path(sys.argv[1]).resolve()
manifest = {}
for row in (source/'SHA256SUMS').read_text(encoding='utf8').splitlines():
    digest, name = row.split('  ', 1)
    assert name not in manifest
    assert (source/name).resolve().is_relative_to(source)
    assert hashlib.sha256((source/name).read_bytes()).hexdigest()==digest, name
    manifest[name] = digest
assert len(manifest)==200
assert set(p.relative_to(source).as_posix() for p in (source/'src').glob('*.lean')) == {
    p for p in manifest if p.endswith('.lean')}
print('Verified SHA256SUMS for',len(manifest),'files including every Lean source.')
code = (source/'src'/'Numbers.lean').read_text(encoding='utf8')
print('Numbers.lean SHA-256', manifest['src/Numbers.lean'])

# The accepted expression grammar consists of hexadecimal naturals and
# parenthesized radix splits. Interpret them by shifts and concatenation.
atom = re.compile(r'0x[0-9a-fA-F]+')
middle = re.compile(r' \* 2\^([1-9][0-9]*) \+ ')
def decode(s,pos=0):
    if s[pos]!='(':
        m = atom.match(s,pos)
        assert m
        return int(m.group(),16),m.end()
    high,pos = decode(s,pos+1)
    m = middle.match(s,pos)
    assert m
    nbits = int(m[1])
    assert nbits < 4_000_000
    low,pos = decode(s,m.end())
    assert low.bit_length()<=nbits and s[pos]==')'
    return (high << nbits) | low, pos+1

def read(name):
    anchor = 'private def '+name+' : Nat :=\n  '
    assert code.count(anchor)==1
    digits = code.split(anchor,1)[1].splitlines()[0]
    n,end = decode(digits)
    assert end == len(digits)
    return n
a,n,w = [read(name) for name in ['lo','hi','edge']]
for label,x in [('cutoff',a),('last',n),('side',w),('number of tiles',n-a)]:
    bits = x.bit_length()
    print(label,'bits',bits,'big-endian SHA-256',
          hashlib.sha256(x.to_bytes((bits+7)//8,'big')).hexdigest())
assert 1 <= a < (1<<1_600_000)
assert (1<<2_000_000) <= n <= (1<<2_000_002)
assert (1<<3_000_000) <= w <= (1<<3_000_002)
assert a+1<n<w
# Compute by paired deviations from the mean, independently of the
# endpoint polynomial used by the Lean theorem.
m = n-a
assert 12*w*w == m*(3*(n+a+1)**2 + (m-1)*(m+1))
print('Exact centered second moment and all dimension bounds pass.',flush=True)
k = math.isqrt(m)
assert k*k == m and k%2 == 1
v,s = divmod(w,k)
assert not s and (n+a+1)%2 == 0
mean = (n+a+1)//2
A,B = v-mean,v+mean
assert 0 < A < B and A%2==B%2==0 and 12*A*B == m*m-1
c = 5**180000
# Recover d directly from B. Check the defining quadratic roots with no
# explicit real approximation. Successive candidate values are coprime to 5.
d,rem = divmod(B*c,m+1)
assert not rem and d%5
assert 12*d*A == c*(m-1)
prev = d-1 if (d-1)%5 else d-2
def side_test(b):
    return 12*b*(b-c)-c*c
assert side_test(prev) <= 0 < side_test(d)
# The root 2 mod 5 has a unique lift since 2x is a unit. Coprimality
# of c and 24d then makes the following congruences unique modulo 24cd.
assert (k*k+1)%c == 0 and k%5==2 and k%(24*d)==1
assert 0 <= k-(3<<999999) < 24*c*d
print('Recovery of k, A, B, c, d, root class and least representatives passes.')
print('This arithmetic audit alone makes no inference about placement.')
