"""Weighted pair sectors and certified six-electron two-hole PQG in the eight-orbital space."""
from certify import ROOT,F,UNIT,basis,enclosed,comparator,ci_enclose
import json
from itertools import combinations_with_replacement,combinations
from math import sqrt
import numpy as np

def pair_bottom(h,v,triplet):
    m=len(h)
    pairs=list(combinations(range(m),2) if triplet else combinations_with_replacement(range(m),2))
    u=np.zeros((m*m,len(pairs)))
    sign=-1 if triplet else 1
    for k,(a,b) in enumerate(pairs):
        if a==b:
            u[m*a+b,k]=1
        else:
            u[m*a+b,k],u[m*b+a,k]=1/sqrt(2),sign/sqrt(2)
    matrix=np.kron(h,np.eye(m))/5+np.kron(np.eye(m),h)/5+v.transpose(0,2,1,3).reshape((m*m,)*2)
    return float(np.linalg.eigvalsh(u.T@matrix@u)[0])

def main():
    beta=16;r=25
    h,w,v,vc,_=basis(r)
    one=h+w/beta
    rows=[]
    for core,kernel in [(False,v),(True,vc)]:
        hi,ki=enclosed(r,beta=beta,core=core)
        for eta in map(F,['0','0.25','0.5','1']):
            # Fractions here have exact binary representation.
            er=kernel*float(eta); eis=ki*float(eta)
            a,b,pairs,eh,ev=comparator(one,er,hi,eis)
            lo,up=ci_enclose(one,er,6,(a,b,pairs))
            err=48*eh+420*ev
            sing=pair_bottom(one,er,False);trip=pair_bottom(one,er,True)
            rows.append(dict(kernel='core' if core else 'full',eta=str(eta),
                             normalized_PQG_interval=[str(lo-err),str(up+err)],
                             spin_singlet_pair_float=sing,spin_triplet_pair_float=trip,
                             hall_post_S_0_to_3_float=[n*sing+(15-n)*trip for n in (6,5,3,0)]))
    pauli_lo,pauli_hi=map(F,rows[0]['normalized_PQG_interval'])
    for item in rows:
        lo,hi=map(F,item['normalized_PQG_interval'])
        item['pauli_gain_interval']=[str(lo-pauli_hi),str(hi-pauli_lo)]
        print(item['kernel'],item['eta'],float(lo),float(lo-pauli_hi),item['hall_post_S_0_to_3_float'][0])
    (ROOT/'weighted_certified.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':
    main()
