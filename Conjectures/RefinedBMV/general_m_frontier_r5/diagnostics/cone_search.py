"""Exact evaluations to select low-support certificates; only subsequent proofs certify them."""
from affine import EDGES, border, charts
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb,prod,log
from collections import defaultdict


def point(roots,n):
    @cache
    def w(s):
        a=[1]+[0]*n
        for i in s:
            z=roots[i]**4
            for j in range(1,n+1):a[j]+=z*a[j-1]
        return a[n]-comb(n+3,3)*prod(roots[i] for i in s)**n
    raw=defaultdict(int)
    for (p,ss),c in border().items():
        raw[p]+=c*prod(w(s) for s in ss)
    g=[(roots[j]-roots[i])*roots[j]**(2*n-1) for i,j in EDGES]
    return {p:c*prod(z**(4-k) for k,z in zip(p,g)) for p,c in raw.items()}


def sample():
    powers=sorted({p for p,_ in border()})
    bad={(1,2,2),(1,3,1),(1,1,3)}
    good=[p for p in powers if p not in bad]
    limits={p:{g:float('-inf') for g in good} for p in bad}
    rows=set(charts().values())
    paired=[]
    grid=[(1,b,c) for b in (2,4,8,15) for c in (b+1,2*b,5*b)]+[(r,r+i,r+i+j) for r in (5,30,200) for i,j in ((1,1),(1,4),(4,1),(1,16),(16,1))]
    for n in (1,18,64,128):
        for roots in grid:
            z=point(roots,n)
            for p in good:
                if z[p]<=0:raise ArithmeticError(('donor failure',p,roots,n))
            for p in bad:
                if z[p]<0:
                    for g in good:
                        limits[p][g]=max(limits[p][g],log(-z[p])-log(z[g]))
    import math
    for p in sorted(bad):
        print(p,[(g,round(math.exp(t),5) if t<10 else 'large') for g,t in sorted(limits[p].items(),key=lambda item:item[1])],flush=True)
    for row in rows:
        available=dict(row)
        needs=[p for p in bad if p in available]
        options=[]
        for p in needs:
            choices=[]
            for g,t in limits[p].items():
                if g not in available or t>10:continue
                # Small rational donor cost, rounded outwards from example ratios.
                ratio=math.exp(t)
                possibles=[Q(i,j) for j in (1,2,3,4,6,8,12,16) for i in range(1,51) if i/j>ratio*1.02]
                if possibles:choices.append((g,min(possibles)))
            options.append(choices)
        best=None
        for choice in product(*options):
            spent=defaultdict(Q)
            for p,(g,ratio) in zip(needs,choice):spent[g]+=ratio*available[p]
            if any(v>available[g] for g,v in spent.items()):continue
            score=sum(float(v)/available[g] for g,v in spent.items())
            if best is None or score<best[0]:best=score,choice
        paired.append(best is not None)
    print('rows admitting individual sampled donors',sum(paired),'of',len(rows))


if __name__=='__main__':sample()
