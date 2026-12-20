"""Dihedral finite-grid half-path Gram feasibility, including exact rational recovery."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, prod

import numpy as np


def weight(roots,n,m):
    # Divide by the common positive product of roots^n (diagonal congruence).
    h = [1] + [0]*n
    for x in roots:
        a = x**m
        for k in range(1,n+1):
            h[k] += a*h[k-1]
    return Q(h[n],comb(n+m-1,m-1)) / prod(t**n for t in roots) - 1


def orbit(w):
    return min(v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w)))


def ldl(block):
    a = [row[:] for row in block]
    pivots = []
    for i in range(len(a)):
        pivot = a[i][i]
        if pivot <= 0:
            return None
        pivots.append(pivot)
        for j in range(i+1,len(a)):
            for k in range(j,len(a)):
                a[j][k] -= a[i][j]*a[i][k]/pivot
    return pivots


def model(m,d):
    r = m//2
    odd = m % 2
    length = r-1+odd
    paths = list(product(range(d),repeat=length))
    blocks, variables, lookup = [],[],{}
    for a,c in ([(i,i) for i in range(d)] if odd else product(range(d),repeat=2)):
        kept = [p for p in paths if not (a==c and p==(a,)*length)]
        block = np.empty((len(kept),len(kept)),int)
        for i,p in enumerate(kept):
            for j in range(i+1):
                q = kept[j]
                v = len(variables)
                block[i,j] = block[j,i] = v
                lookup[a,c,p,q] = lookup[a,c,q,p] = v
                variables.append(orbit((a,)+p+(() if odd else (c,))+q[::-1]))
        blocks.append(block)
    equations = []
    for w in sorted(set(variables)):
        counts = {}
        for s in range(m):
            v = w[s:]+w[:s]
            key = ((v[0],v[0],v[1:r+1],v[r+1:][::-1]) if odd else
                   (v[0],v[r],v[1:r],v[r+1:][::-1]))
            if key in lookup:
                j = lookup[key]
                counts[j] = counts.get(j,0)+1
        equations.append((w,counts))
    assert set(variables)=={orbit(w) for w in product(range(d),repeat=m) if len(set(w))>1}
    assert sorted(i for _,row in equations for i in row)==list(range(len(variables)))
    return blocks,variables,equations


def solve(n,m,roots,iters,equilibrate=False,margin_factor=.025):
    blocks,variables,eq = model(m,len(roots))
    target = [m*weight(tuple(roots[i] for i in w),n,m) for w,_ in eq]
    t = np.asarray(target,float)
    # Each free Gram entry has exactly one dihedral word orbit.
    rows, coefficients = np.empty(len(variables),int),np.empty(len(variables))
    for j,(_,row) in enumerate(eq):
        for i,c in row.items():
            rows[i],coefficients[i] = j,c
    norm = np.ones(len(variables))
    for b in blocks:
        norm[b] = 2
        norm[b.diagonal()] = 1
    scales = np.ones(len(variables))
    if equilibrate:
        for b in blocks:
            diagonal = np.sqrt(t[rows[b.diagonal()]]/m)
            scales[b] = diagonal[:,None]*diagonal[None,:]
        coefficients *= scales/t[rows]
        t = np.ones_like(t)
    corr = coefficients/norm
    den = np.bincount(rows,weights=corr*coefficients)
    def affine(x):
        residual = t-np.bincount(rows,weights=coefficients*x)
        return x+corr*(residual/den)[rows]
    def min_eig(x):
        return min(np.linalg.eigvalsh(x[b])[0] for b in blocks)

    margin = min(t)/m*margin_factor
    x = affine(np.zeros(len(variables)))
    for step in range(iters+1):
        a = affine(x)
        minimum = min_eig(a)
        if minimum > 1e-9*max(1,max(t)):
            break
        y = 2*a-x
        z = y.copy()
        for b in blocks:
            eig,v = np.linalg.eigh(y[b])
            z[b]=(v*np.maximum(eig,margin))@v.T
        x += z-a
    record=dict(n=n,m=m,roots=list(map(str,roots)),physical_grid="roots^m",
                steps=step,equilibrated=equilibrate,margin_factor=margin_factor,minimum_eigenvalue=float(minimum),equations=len(eq),
                block_sizes=[len(b) for b in blocks], variables=len(variables))
    if minimum<=0:
        return dict(**record,status="unresolved")
    rational=[Q(round(v*10**13),10**13) for v in a*scales]
    for j,(_,row) in enumerate(eq):
        residual = target[j]-sum(rational[i]*c for i,c in row.items())
        pivot = max(row,key=lambda i: row[i]*scales[i])
        rational[pivot] += residual/row[pivot]
    pivots=[]
    for block in blocks:
        ps=ldl([[rational[i] for i in row] for row in block])
        if ps is None:
            return dict(**record,status="rounding_failed")
        pivots.extend(ps)
    assert all(target[j]==sum(rational[i]*c for i,c in row.items()) for j,(_,row) in enumerate(eq))
    return dict(**record,status="exact_grid_gram",exact_residual="0",
                minimum_pivot=str(min(pivots)),grams_packed=list(map(str,rational)))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--iters",type=int,default=1800)
    p.add_argument("--extended",action="store_true")
    p.add_argument("--conditioned",action="store_true")
    p.add_argument("--wide",action="store_true")
    args=p.parse_args()
    grids = [(4,range(1,25),[Q(1),Q(21,20),Q(11,10)]),
                             (6,[3,4,5,6,7,8,9,12],[Q(1),Q(21,20),Q(11,10)]),
                             (8,[4,5,6,7,8,9,12],[Q(1),Q(11,10)])]
    if args.extended:
        grids = [(4,range(1,25),[Q(1)+Q(i,40) for i in range(5)]),
                 (6,[6,7,8,9,12],[Q(1)+Q(i,40) for i in range(4)]),
                 (8,[4,5,6,7,8,9,12],[Q(1),Q(21,20),Q(11,10)]),
                 (5,[5],[Q(1)+Q(i,40) for i in range(5)]),
                 (5,[5],[Q(1)+Q(i,60) for i in range(6)]),
                 (4,[24],[Q(1),Q(7,6),Q(4,3),Q(3,2),Q(5,3)]),
                 (6,[12],[Q(1),Q(11,10),Q(6,5),Q(13,10)])]
    if args.conditioned:
        grids = [(5,[5],[Q(1)+Q(i,70) for i in range(8)]),
                 (5,[5],[Q(1)+Q(i,10) for i in range(5)]),
                 (5,[5],[Q(1)+Q(i,8) for i in range(6)]),
                 (4,[24],[Q(1),Q(7,6),Q(4,3),Q(3,2),Q(5,3)])]
    if args.wide:
        grids=[(4,[24],[Q(1),Q(7,6),Q(4,3),Q(3,2),Q(5,3)])]
    for m,degrees,roots in grids:
        for n in degrees:
            print(json.dumps(solve(n,m,roots,args.iters,equilibrate=args.conditioned or args.wide,margin_factor=.002 if args.wide else .025)),flush=True)
