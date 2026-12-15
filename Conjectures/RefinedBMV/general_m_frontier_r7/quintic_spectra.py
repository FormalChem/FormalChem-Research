"""Exact ordered-spectrum expansion, plus coefficientwise central-edge Gram search."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement,product
from math import comb,prod,gcd
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'general_m_frontier'),str(HERE.parent/'assault_quartic')]
from gauge import model,ldl
from gram_solver import solve
import numpy as np

SLOTS=list(combinations_with_replacement(range(3),5))

@cache
def exps(n,p):
    s=tuple(p.count(i) for i in range(3))
    out=Counter()
    for a in range(n+1):
        for b in range(n+1-a):
            v=(a,b,n-a-b)
            f=prod(comb(t+k-1,t) if k else int(t==0) for t,k in zip(v,s))
            if f:out[5*b,5*v[2]]+=f
    out[n*s[1],n*s[2]]-=comb(n+4,4)
    return out

@cache
def coeff(n,k):
    return [[sum(f*comb(b,j)*comb(c,k-j) for (b,c),f in exps(n,p).items() if b>=j and c>=k-j)
             for j in range(k+1)] for p in SLOTS]

def bernstein(n,k,L,R,H):
    # t=(L+(R-L)y)/H. Bernstein coefficients, scaled by H^k k!.
    from math import factorial
    rows=[]
    for i in range(k+1):
        mult=[sum(comb(j,a)*L**(j-a)*(R-L)**a*comb(i,a)*(factorial(k)//comb(k,a))
                      for a in range(min(i,j)+1))*H**(k-j) for j in range(k+1)]
        rows.append(tuple(sum(x*y for x,y in zip(p,mult)) for p in coeff(n,k)))
    return rows

def gram(r,structure):
    if min(r)<0:return None,'negative_scalar'
    blocks,variables,eq=structure
    val={w:r[SLOTS.index(tuple(sorted(w)))] for w,_ in eq}
    v=[val[w] for w in variables]
    kept=[]
    for b in blocks:
        ks=[i for i,j in enumerate(b.diagonal()) if v[j]]
        if ks: kept.append(b[np.ix_(ks,ks)])
    order=[]; scales=[]
    for b in kept:
        for i in range(len(b)):
            for j in range(i,len(b)):
                order.append(b[i,j])
                scales.append((v[b[i,i]],v[b[j,j]]))
    rows=[]; rowinfo=[]
    for w,counts in eq:
        ww=val[w]
        div=ww or max(r)
        co=[counts.get(p,0) for p in order]
        if not any(co):
            if ww:return None,'missing'
            continue
        rows.append([c*((a/div)*(b/div))**.5 if c else 0. for c,(a,b) in zip(co,scales)]+[5*ww/div])
        rowinfo.append((co,ww))
    if not rows:return [],'zero'
    pt,_,info=solve(list(map(len,kept)),rows,90,tolerance=2e-9)
    if info['scaled_residual']>1e-6 or info['scaled_minimum_eigenvalue']<1e-8:
        return None,round(info['scaled_minimum_eigenvalue'],7)
    for bits in (12,22,33,44):
        # recover exact dimensionless rotation fractions then enforce each orbit.
        from math import sqrt
        z=[F(round(x*sqrt((a/max(r))*(b/max(r)))*(1<<bits)),1<<bits)*max(r) for x,(a,b) in zip(pt,scales)]
        for co,w in rowinfo:
            j=max((j for j,c in enumerate(co) if c),key=lambda j:co[j]*prod(scales[j])**.5)
            z[j]+=(5*w-sum(c*y for c,y in zip(co,z) if c))/co[j]
        packed=dict(zip(order,z))
        if all(ldl([[packed[j] for j in row] for row in b]) for b in kept):
            return [[str(packed.get(j,0)) for j in range(len(variables))]],'exact'
    return None,'rounding'

if __name__=='__main__':
    n=int(sys.argv[1]); ss=model(5,3)
    for k in range(2,5*n+1):
        rows=bernstein(n,k,1,3,4)
        outcome=[gram(rows[i],ss)[1] for i in sorted({0,k//2,k})]
        print(k,outcome,flush=True)
