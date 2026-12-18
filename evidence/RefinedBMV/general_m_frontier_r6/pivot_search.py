"""Test if individual cleared spectral Newton coefficients admit a PSD phase bound."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from fractions import Fraction as Q
from math import comb,prod,sqrt
from pathlib import Path
import json

from affine import source,gap_product
from quintic import SLOTS,walks

def coefficient_rows(n):
    full=[]
    for l in range(len(SLOTS)):
        co,den=source(tuple(int(i==l) for i in range(len(SLOTS))))
        add=gap_product(tuple(4-k for k in den))
        rr=Counter()
        for (a,b,p,q),v in co.items():
            z=sum(c*comb(n+4,k) for k,c in enumerate(v))
            for (i,j),c in add.items():
                rr[a*n+p+i,b*n+q+j]+=z*c
        full.append({k:v for k,v in rr.items() if v})
    keys=set.union(*(set(p) for p in full))
    xs,ys=[sorted({k[i] for k in keys}) for i in (0,1)]
    def calc(p):
        rows=[]
        for x in xs:
            cy=[p.get((x,y),0) for y in ys]
            col=[]
            for j,y in enumerate(ys):
                col.append(sum(cy[j:]))
                for k in range(j+1,len(ys)):
                    cy[k]*=ys[k]-y
            rows.append(col)
        out=[]
        for i,x in enumerate(xs):
            out.extend(map(sum,zip(*rows[i:])))
            for j in range(i+1,len(xs)):
                rows[j]=[v*(xs[j]-x) for v in rows[j]]
        return out
    return list(zip(*map(calc,full))),(xs,ys)

@cache
def donor_model():
    pos=[]
    neg=[]
    for (s,z,p,t),c in sorted(walks().items()):
        if s in SLOTS:
            (neg if t else pos).append((SLOTS.index(s),s,tuple(2*k+t for k in p),c))
    pairs=[]
    for h,(_,s,e,_) in enumerate(neg):
        for i,j in combinations_with_replacement(range(len(pos)),2):
            f,g=pos[i],pos[j]
            if any(a+b!=2*k for a,b,k in zip(f[1],g[1],s)):
                continue
            diff=[2*k-a-b for a,b,k in zip(f[2],g[2],e)]
            if min(diff)<0:
                continue
            # In the negative-phase region the normalized squared edges sum to <=1.
            d=sum(diff)
            gain=prod((v/d)**(v/4) for v in diff if v) if d else 1.
            pairs.append((i,j,h,gain))
    return pos,neg,pairs

def assess(r):
    import numpy as np
    from scipy.optimize import linprog
    pos,neg,pairs=donor_model()
    if not any(r):
        return True
    if min(r)<0:
        return False
    caps=[c*r[i] for i,_,_,c in pos]
    needs=[c*r[i] for i,_,_,c in neg]
    if not any(needs):
        return True
    # Scale each AM-GM pair to donor availability. Rows have unit RHS.
    cols=[]
    for i,j,h,g in pairs:
        if not caps[i] or not caps[j] or not needs[h]:
            continue
        efficiency=sqrt((caps[i]/needs[h])*(caps[j]/needs[h]))*2/g
        for shift in (-2,-1,0,1,2):
            v=np.zeros(len(caps)+len(needs))
            v[i]+=2.**shift
            v[j]+=2.**-shift
            v[len(caps)+h]=-efficiency
            cols.append(v)
    if not cols:
        return False
    b=[int(k>0) for k in caps]+[-int(k>0) for k in needs]
    return linprog(np.ones(len(cols)),A_ub=np.array(cols).T,b_ub=b,bounds=(0,None),
                   method='highs',options={'threads':1}).success

if __name__=='__main__':
    from argparse import ArgumentParser
    ap=ArgumentParser()
    ap.add_argument('n',type=int)
    opt=ap.parse_args()
    rows,(xs,ys)=coefficient_rows(opt.n)
    positive=[r for r in rows if any(r)]
    bad=sum(min(r)<0 for r in positive)
    print(json.dumps(dict(n=opt.n,rows=len(positive),negative_scalar_rows=bad,shape=[len(xs),len(ys)])),flush=True)
    indexes=[i for i,r in enumerate(rows) if any(r) and min(r)>=0]
    for i in indexes[::max(1,len(indexes)//30)]:
        r=rows[i]
        print(json.dumps(dict(index=divmod(i,len(ys)),amgm_feasible=bool(assess(r)))),flush=True)
