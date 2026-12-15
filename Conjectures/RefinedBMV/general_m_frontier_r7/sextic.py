"""Polynomial half-path Grams in independent cyclic spectral variables."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement as pairs
from math import comb
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/p) for p in ('assault_quartic','frontier_beyond','kernel_general')]
from gram_solver import solve
from faces import recover_on_common_denominator, identify_exposer, restrict
from verify_quartic import with_explicit_ldl

@cache
def parts(n,m):
    if m==1:
        return [(n,)]
    return [(i,)+j for i in range(n+1) for j in parts(n-i,m-1)]

@cache
def orbit(w):
    return min(x[k:]+x[:k] for x in (w,w[::-1]) for k in range(len(x)))

def features(n):
    # Even and odd reflection types on the path, with the constant
    # evaluation removed on the even side (the scalar-A exposed face).
    ev=[]
    od=[]
    for v in parts(n,4):
        w=v[::-1]
        if w<v: continue
        ev.append({v:1} if v==w else {v:1,w:1})
        if w!=v: od.append({v:1,w:-1})
    ref=ev[0]
    dif=[]
    for f in ev[1:]:
        g={i:c*sum(ref.values()) for i,c in f.items()}
        g.update({i:-c*sum(f.values()) for i,c in ref.items()})
        dif.append(g)
    return [dif,od]

def equations(n,extra,root=1):
    degree=n*root
    assert degree%6==0
    # Numerator multiplied by (sum x_i)^extra; denominator is a positive
    # Laplace kernel on two length-three paths with the endpoints fixed.
    weights=[(0,0),(1,1)] if (degree+extra)%2==0 else [(1,0),(0,1)]
    specs=[]
    cols=[]
    for wa,wc in weights:
        for group in (features((degree+extra-wa-wc)//2) if wa==wc else
                      [unreflected((degree+extra-wa-wc)//2)]):
            if not group: continue
            specs.append((wa,wc,group))
            for i,j in pairs(range(len(group)),2):
                col=Counter()
                for u,p in group[i].items():
                    for v,q in group[j].items():
                        word=(wa+u[0]+v[0],u[1],u[2],wc+u[3]+v[3],v[2],v[1])
                        col[orbit(word)]+=p*q*(1+(i!=j))
                cols.append(col)
    rhs=Counter()
    for v in parts(n,6):
        coeff=1
        for shift in parts(extra,6):
            from math import factorial,prod
            rhs[orbit(tuple(root*a+b for a,b in zip(v,shift)))]+=coeff*factorial(extra)//prod(factorial(i) for i in shift)
    for shift in parts(extra,6):
        rhs[orbit(tuple(degree//6+b for b in shift))]-=comb(n+5,5)*factorial(extra)//prod(factorial(i) for i in shift)
    keys=sorted(set(rhs)|{k for col in cols for k in col})
    return specs,keys,[tuple(col[k] for col in cols)+(rhs[k],) for k in keys]

def unreflected(n):
    basis=parts(n,4)
    return [{u:1,basis[0]:-1} for u in basis[1:]]

def search(n,extra,root=1):
    specs,keys,rows=equations(n,extra,root)
    sizes=[len(s[2]) for s in specs]
    transforms=None
    for step in range(8):
        sel=[i for i,row in enumerate(rows) if any(row)]
        rows=[rows[i] for i in sel]
        keys=[keys[i] for i in sel]
        point,dual,info=solve(sizes,rows,120,tolerance=1e-9)
        print('poly',n,extra,sizes,info,flush=True)
        if info['scaled_minimum_eigenvalue']>1e-7 and info['scaled_residual']<1e-6:
            result=recover_on_common_denominator(rows,point,sizes)
            if result:
                blocks=[]
                for b,(s,m,piv) in enumerate(zip(specs,*result)):
                    if not m: continue
                    f=[[[*v,c] for v,c in g.items()] for g in s[2]]
                    blocks.append(with_explicit_ldl(dict(anchor_powers=s[:2],features=f,transform=transforms[b] if transforms else None,matrix=m,ldl_pivots=piv)))
                (HERE/f'sextic_{n}_{extra}.json').write_text(json.dumps(dict(n=n,extra=extra,root=root,blocks=blocks),default=str)+'\n')
                return
        if info['scaled_minimum_eigenvalue'] < -1e-6 or info['scaled_residual']>1e-4:
            print('dual',[(k,round(v/max(abs(dual)),5)) for k,v in zip(keys,dual) if abs(v)>1e-4*max(abs(dual))],flush=True)
            return
        cut=identify_exposer(rows,sizes,dual)
        if not cut:return
        rows,transforms=restrict(rows,sizes,[cut[0]],transforms)
        sizes=[len(x) for x in transforms]

if __name__=='__main__':
    search(*map(int,sys.argv[1:]))
