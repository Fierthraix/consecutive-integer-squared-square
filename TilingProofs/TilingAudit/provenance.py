"""Inventory by direct byte equality against the credited PSR-68 archive."""
from pathlib import Path
from zipfile import ZipFile
import hashlib,sys,difflib

src = Path(sys.argv[1]).resolve()
archive = Path(sys.argv[2]).resolve()
assert __debug__ and hashlib.sha256(archive.read_bytes()).hexdigest() == '231fb367ecdf189b0c70f530e11f17636fe93a32329ef1a67afe955a4c3329d9'
print('PSR-68 archive SHA-256 matches the claimed release.')
with ZipFile(archive) as z:
    base = {name.split('/')[1][:-5]:z.read(name) for name in z.namelist() if name.startswith('Base/') and name.endswith('.lean')}
current = {p.stem:p.read_bytes() for p in (src/'src').glob('*.lean')}
unchanged = sorted(k for k in current if k in base and current[k]==base[k])
changed = sorted(k for k in current if k in base and current[k]!=base[k])
print('Exact matches',len(unchanged),'of',len(current),'files, including ReplayProof:', 'ReplayProof' in unchanged)
print('Added:',*sorted(set(current)-set(base)))
print('Unselected from Base:',*sorted(set(base)-set(current)))
print('Changed:',len(changed),'files')
for name in changed:
    delta=list(difflib.unified_diff(base[name].decode('utf8').splitlines(),current[name].decode('utf8').splitlines()))
    print(' ',name,'+',sum(s.startswith('+') for s in delta)-1,'-',sum(s.startswith('-') for s in delta)-1)
notice=(src/'NOTICE').read_text().split('refinement statement:')[-1].split()
assert sorted(notice)==changed
assert set(current)-set(base)=={'Numbers','SquareResult'}
assert 'ReplayProof' in unchanged
print('The change inventory agrees with NOTICE.')
