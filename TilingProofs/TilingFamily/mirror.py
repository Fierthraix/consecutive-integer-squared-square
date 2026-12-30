"""Produce closed lists of literal primes and use the kernel to verify projections."""
import re
def mirror(data,original,g):
    ends=[]
    rows={}
    for p in sorted(original.glob('End'+g+'*.lean')):
        ends.extend(re.findall(r'\((\d+),\d+,\d+\)',p.read_text()))
    for p in sorted(original.glob('Regular'+g+'*.lean')):
        for idx,row in re.findall(r'def regular'+g+r'(\d+) :.*?rowOf \[(.*?)\] rfl',p.read_text(),re.S):
            rows[idx]=re.findall(r'\((\d+),\d+\)',row)
    assert len(ends)==90 and len(rows)==30 and sum(map(len,rows.values()))==2611
    text=data.decode()
    lit=lambda ns:'['+','.join(ns)+']'
    er='def plainEnd'+g+' : List Nat := '+lit(ends)+'\n'
    er+='theorem plainEnd'+g+'_eq : terminal'+g+'.ps = plainEnd'+g+' := rfl\n'
    for idx,ps in rows.items():
        er+='def plain'+g+idx+' : List Nat := '+lit(ps)+'\n'
        er+='theorem plain'+g+idx+'_eq : regular'+g+idx+'.ps = plain'+g+idx+' := rfl\n'
    er+='def simple'+g+' := ('+lit(['plain'+g+idx for idx in rows])+').flatten.prod * (plainEnd'+g+'.prod * base'+g+')\n'
    er+='theorem amount'+g+'_eq : amount'+g+' = simple'+g+' := by\n'
    er+='  unfold amount'+g+' simple'+g+' total\n'
    er+='  simp only [plainEnd'+g+'_eq,rows,List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,'+','.join('plain'+g+idx+'_eq' for idx in rows)+']\n'
    text=text.replace('theorem tables'+g,er+'theorem tables'+g)
    text=text.replace('(by decide +kernel)','(by rw [plainEnd'+g+'_eq]; decide +kernel)')
    text=text.replace(':= by decide +kernel',':= by rw [amount'+g+'_eq]; decide +kernel')
    return text.encode()
