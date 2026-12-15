"""Positive-coordinate Cholesky / Schur complement chart of the full real Z-matrix cone."""
from collections import defaultdict,Counter
from math import comb,prod
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from functools import cache
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
R6 = str(Path(__file__).resolve().parent.parent / "general_m_frontier_r6")
if R6 not in sys.path:
    sys.path.insert(0, R6)
from quintic import walks

@cache
def monomials(pivot=0):
    # Scale each B entry by c^2: columns (ac,0,0),(-bc,c^2,0),
    # (-dc,-(bd+w),fc). Negative Schur edge magnitude is wc^2.
    variables=[{tuple(int(i==j) for i in range(6)):1} for j in range(6)]
    a,b,c,d,w,f=variables
    def mul(x,y):
        out=Counter()
        for i,j in x.items():
            for k,l in y.items():out[tuple(m+n for m,n in zip(i,k))]+=j*l
        return out
    def sq(x):return mul(x,x)
    ds=[sq(mul(a,c)),sq(mul(b,c))+sq(sq(c)),sq(mul(d,c))+sq(mul(b,d)+Counter(w))+sq(mul(f,c))]
    ed=[mul(mul(a,b),sq(c)),mul(mul(a,d),sq(c)),mul(w,sq(c))]
    cells=defaultdict(Counter)
    for (slot,z,p,t),mult in walks().items():
        if max(slot)==5:continue
        poly={(0,)*6:1}
        for h,k in zip(ds+ed,z+tuple(2*s+t for s in p)):
            for _ in range(k):poly=mul(poly,h)
        word=tuple(i for i,v in enumerate(slot) for _ in range(v))
        for k,v in poly.items():cells[k][word]+=mult*(-1)**t*v
    return dict(cells)

def polynomial(row):
    return {k:v for k,terms in monomials().items() if (v:=sum(row[w]*c for w,c in terms.items()))}

@cache
def donors(keys,negative):
    positive=sorted(set(keys)-set(negative))
    idx={w:i for i,w in enumerate(positive)}
    ans=[]
    for l,w in enumerate(negative):
        for i,p in enumerate(positive):
            q=tuple(2*a-b for a,b in zip(w,p))
            j=idx.get(q,-1)
            if j>=i:ans.append((i,j,l))
    return positive,ans

def sage(row,ret=False):
    import numpy as np
    from scipy.optimize import linprog
    p=polynomial(row);neg=tuple(sorted(k for k,c in p.items() if c<0))
    pos,don=donors(tuple(sorted(p)),neg)
    if not neg:return {} if ret else 'positive'
    # Each pair covers 2 sqrt(P_i P_j) times one negative monomial;
    # approximate weights by dyadic shifts and solve for nonnegative utilizations.
    cols=[];var=[]
    for i,j,l in don:
        for k in range(-16,17,2):
            from math import sqrt
            v=np.zeros(len(pos)+len(neg))
            v[i]=2.**(k/4);v[j]=2.**(-k/4)
            v[len(pos)+l]=-2*sqrt(float(p[pos[i]]/(-p[neg[l]]))*float(p[pos[j]]/(-p[neg[l]])))
            cols.append(v)
            var.append((i,j,l,k))
    if not cols:return 'missing' if not ret else None
    target=np.r_[np.ones(len(pos)),-np.ones(len(neg))]
    sol=linprog(np.ones(len(cols)),A_ub=np.array(cols).T,b_ub=target,bounds=(0,None),method='highs',options={'threads':1})
    return bool(sol.success) if not ret else sol

if __name__=='__main__':
    from ordered_gram import targets
    for k in (2,6,13,20,25,30):
        w=targets(5,6,k,F(1,4),F(1,4),None,'all')[0]
        p=polynomial(w)
        print(k,len(p),sum(v<0 for v in p.values()),sage(w),flush=True)
