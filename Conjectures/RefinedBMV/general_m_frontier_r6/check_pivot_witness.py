"""Recompute witness pivots from the original h_n and each labeled matrix trace."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations
from math import comb,prod
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent

def check(rec):
    n=rec['n']
    denom=Counter()
    for a,b,c in product(range(5),repeat=3):
        denom[5*(a+b),5*(b+c)]+=(-1)**(a+b+c)*comb(4,a)*comb(4,b)*comb(4,c)
    scalar={}
    weights=Counter()
    g=rec['edge_weights']
    L=[[0,-g[0],-g[1]],[-g[0],0,-g[2]],[-g[1],-g[2],0]]
    for i in range(3):
        L[i][i]=-sum(L[i])+rec['diagonal_slack'][i]
    assert min(g)>=0 and min(rec['diagonal_slack'])>=0
    u=rec['squared_congruence']
    assert min(u)>0
    for w in product(range(3),repeat=5):
        s=tuple(sorted(w))
        weights[s]+=prod(u[i]*L[i][j] for i,j in zip(w,w[1:]+w[:1]))
        if s in scalar:
            continue
        h=Counter()
        for bars in combinations(range(n+4),4):
            seq=(-1,)+bars+(n+4,)
            p=[j-i-1 for i,j in zip(seq,seq[1:])]
            h[5*sum(v for v,i in zip(p,s) if i>=1),5*sum(v for v,i in zip(p,s) if i==2)]+=1
        h[n*sum(i>=1 for i in s),n*s.count(2)]-=comb(n+4,4)
        full=Counter()
        for (i,j),c in h.items():
            for (a,b),e in denom.items():
                full[a+i,b+j]+=c*e
        scalar[s]={k:v for k,v in full.items() if v}
    keys=set.union(*(set(p) for p in scalar.values()))
    xs,ys=[sorted({k[i] for k in keys}) for i in (0,1)]
    k,l=rec['index']
    mulx={x:prod(x-t for t in xs[:k]) for x in xs}
    muly={y:prod(y-t for t in ys[:l]) for y in ys}
    v=sum(weights[s]*sum(c*mulx[i]*muly[j] for (i,j),c in p.items()) for s,p in scalar.items())
    assert Q(v)==Q(rec['value']) and v<0
    return dict(n=n,exact_value=str(v),residual=0,axes=[len(xs),len(ys)])

if __name__=='__main__':
    master=HERE/'FINDINGS_R6.json'
    cases=(json.loads(master.read_text())['track_B']['failed_unrestricted_route']['counterexamples'] if master.exists()
           else [json.loads(s) for s in (HERE/'simple_witness.log').read_text().splitlines()])
    for case in cases:
        print(json.dumps(check(case)))
