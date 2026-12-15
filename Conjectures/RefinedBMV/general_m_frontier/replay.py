"""Independent exact reconstruction of all word equations, with rigorous spectral boxes."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import comb,prod
from pathlib import Path


def positive(block,shift=0):
    # Rigorous dyadic Schur complements. The two integer endpoints enclose
    # 2^256 times the corresponding real entry, including after division.
    scale=1<<256
    n=len(block)
    a=[]
    for i,row in enumerate(block):
        current=[]
        for j,x in enumerate(row):
            y=(x-(shift if i==j else 0))*scale
            current.append((y.numerator//y.denominator,-((-y.numerator)//y.denominator)))
        a.append(current)
    for i in range(n):
        pl,ph=a[i][i]
        if pl<=0:
            return False
        for j in range(i+1,n):
            jl,jh=a[i][j]
            for k in range(j,n):
                kl,kh=a[i][k]
                products=(jl*kl,jl*kh,jh*kl,jh*kh)
                low,high=min(products),max(products)
                sub_low=low//(ph if low>=0 else pl)
                sub_high=-((-high)//(pl if high>=0 else ph))
                lo,hi=a[j][k]
                a[j][k]=(lo-sub_high,hi-sub_low)
    return True


def check(row,make_box):
    n,m=row['n'],row['m']
    roots=tuple(map(F,row['roots']))
    d=len(roots)
    packed=iter(map(F,row['grams_packed']))
    odd=m%2
    r=m//2
    inside=list(product(range(d),repeat=r-1+odd))
    blocks=[]
    entries={}
    for a in range(d):
        for c in ([a] if odd else range(d)):
            paths=[p for p in inside if len(set((a,c)+p))>1]
            b=[[F(0) for p in paths] for p in paths]
            for i,p in enumerate(paths):
                for j in range(i+1):
                    q=paths[j]
                    v=next(packed)
                    b[i][j]=b[j][i]=v
                    entries[a,c,p,q]=entries[a,c,q,p]=v
            assert positive(b)
            blocks.append(b)
    assert next(packed,None) is None

    @lru_cache(None)
    def moment(indices):
        physical=[roots[i]**m for i in indices]
        # Newton recurrence k h_k = sum_{j=1}^k p_j h_(k-j).
        power_sums=[sum(x**j for x in physical) for j in range(1,n+1)]
        h=[F(1)]
        for k in range(1,n+1):
            h.append(sum(power_sums[j-1]*h[k-j] for j in range(1,k+1))/k)
        return h[n]/(comb(n+m-1,m-1)*prod(roots[i]**n for i in indices))

    # Reverse-path indexing and all rotations; no orbit/equation data from the solver.
    all_words=d**m
    largest=F(0)
    for w in product(range(d),repeat=m):
        mom=moment(tuple(sorted(w)))
        largest=max(largest,mom)
        total=F(0)
        for j in range(m):
            cycle=w[j:]+w[:j]
            start=cycle[0]
            end=start if odd else cycle[r]
            key=(start,end,cycle[1:r+odd],tuple(reversed(cycle[r+1:])))
            total+=entries.get(key,F(0))
        assert total==m*(mom-1)
    out=dict(n=n,m=m,roots=row['roots'],words=all_words,pd_blocks=len(blocks),
             exact_max_residual="0")
    if make_box:
        delta=F(1,10**5)
        while not all(positive(b,delta) for b in blocks):
            delta/=10
        size=max(map(len,blocks))
        eps=F(1,1000)
        def bound():
            return size*m*largest*((1+eps)**(2*n*(m-1))-1)
        while bound()>=delta:
            eps/=10
        out.update(uniform_eigenvalue_lower_bound=str(delta),
                   multiplicative_root_radius=str(eps),box_perturbation_bound=str(bound()),
                   box_bound_decimal=float(bound()),
                   box="one common root per label, xi/(1+eps) <= xi_prime <= xi*(1+eps)")
    return out


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("files",nargs="+",type=Path)
    args=p.parse_args()
    for file in args.files:
        for row in map(json.loads,file.open()):
            if row['status']=='exact_grid_gram':
                print(json.dumps(dict(source=file.name,**check(row,row['m']==5))),flush=True)
            else:
                print(json.dumps(dict(source=file.name,n=row['n'],m=row['m'],roots=row['roots'],
                                      status='no_certificate_to_replay')),flush=True)
