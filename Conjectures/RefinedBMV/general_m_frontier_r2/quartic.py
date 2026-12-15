"""Exact d=3 quartic invariant reduction and a sufficient coefficient sign check."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from functools import lru_cache
from math import comb, prod, factorial
import json

import numpy as np

EDGES = tuple(combinations(range(3),2))


class Poly(dict):
    """Homogeneous polynomials in the three squared off-diagonal moduli."""
    def __add__(self, other):
        c = Poly(self)
        for k,v in other.items():
            c[k] = c.get(k,0)+v
        return c

    def __sub__(self, other):
        return self+other.scaled(-1)

    def __mul__(self, other):
        c = Poly()
        for a,x in self.items():
            for b,y in other.items():
                k = tuple(i+j for i,j in zip(a,b))
                c[k] = c.get(k,0)+x*y
        return c

    def scaled(self, value):
        return Poly({k:v*value for k,v in self.items()})


def quintic(w):
    p = {edge:Poly({tuple(int(i==j) for j in range(3)):1}) for i,edge in enumerate(EDGES)}
    p.update({(j,i):p[i,j] for i,j in EDGES})
    D = [[Poly() for _ in range(3)] for _ in range(3)]
    c = Poly()
    v = []
    for i in range(3):
        j,k = [u for u in range(3) if u!=i]
        v.append(w(i,i,j,k))
        c += (p[i,j]*p[i,k]).scaled(v[-1])
    for i,j in EDGES:
        D[i][i] += p[i,j].scaled(w(i,i,i,j))
        D[j][j] += p[i,j].scaled(w(i,j,j,j))
        half = w(i,i,j,j)/2
        D[i][j] = D[j][i] = p[i,j].scaled(half)
        c += (p[i,j]*p[i,j]).scaled(half)
    adj = [[None]*3 for _ in range(3)]
    for i,j in product(range(3),repeat=2):
        r,s = [k for k in range(3) if k!=j]
        t,u = [k for k in range(3) if k!=i]
        adj[i][j] = (D[r][t]*D[s][u]-D[r][u]*D[s][t]).scaled((-1)**(i+j))
    det = sum((D[0][j]*adj[j][0] for j in range(3)),Poly())
    vv = sum((adj[i][j].scaled(v[i]*v[j]) for i,j in product(range(3),repeat=2)),Poly())
    return det*c - (p[0,1]*p[1,2]*p[0,2])*vv


def finite_weight(roots,n):
    @lru_cache(None)
    def weight(indices):
        a = [roots[i]**4 for i in indices]
        h = [1]+[0]*n
        for x in a:
            for k in range(1,n+1):
                h[k] += x*h[k-1]
        return Q(h[n], comb(n+3,3))-prod(roots[i] for i in indices)**n
    return lambda *idx: weight(tuple(sorted(idx)))


def rising(x,k):
    return prod(range(x,x+k))


def nested_moment(k,l):
    def weight(*idx):
        s = sum(i>0 for i in idx)
        t = idx.count(2)
        return Q(rising(s+l,k)*rising(t,l),rising(4,k+l))-Q(s,4)**k*Q(t,4)**l
    return weight


def inspect(name,w):
    poly = quintic(w)
    neg = {','.join(map(str,k)):str(v) for k,v in poly.items() if v<0}
    return dict(case=name,terms=len(poly),negative=neg,positive=sum(v>0 for v in poly.values()))


if __name__=='__main__':
    for roots in ((1,2,3),(1,10,11),(1,2,30),(4,5,6),(10,11,30),(6,9,10),(20,21,22)):
        for n in (1,2,3,4,5,8,12,24,48,96):
            print(json.dumps(inspect([roots,n],finite_weight(roots,n))),flush=True)
    for k in range(31):
        for l in range(31):
            if k+l>=2:
                print(json.dumps(inspect(['nested',k,l],nested_moment(k,l))),flush=True)

