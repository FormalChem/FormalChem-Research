"""Interval Slater integrals for three s functions and the full p multiplet."""
import json
import sys
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path

import numpy as np
from mpmath import iv
from sympy import Rational
from sympy.physics.wigner import gaunt

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / 'newtool_feshbach_be2m'))
from certify import interval, polys, rational_endpoint, upper_abs

iv.dps = 70
SCALE = 10**12
RAD = [0, 1, 2, 3, 3, 3]
ELL = [0, 0, 0, 1, 1, 1]
MAG = [0, 0, 0, -1, 0, 1]


@lru_cache(None)
def angular(shells, magnetic, i, j, k, l, rank):
    a, b, c, d = (magnetic[t] for t in (i, j, k, l))
    if a-b != d-c:
        return iv.mpf(0)
    from sympy import pi, simplify
    q = a-b
    sign = (-1)**((a+c+q) % 2)
    coef = simplify(sign*4*pi/(2*rank+1) *
                    gaunt(shells[i], shells[j], rank, -a, b, q) *
                    gaunt(shells[k], shells[l], rank, -c, d, -q))
    square = Rational(coef**2)
    mag = iv.sqrt(interval(F(int(square.p), int(square.q))))
    return -mag if coef < 0 else mag


def build(radius, extended=False):
    z = [F(92,25), F(47,50), F(5,2*radius), F(3,radius)]
    rad=RAD.copy()
    ell=ELL.copy()
    mag=MAG.copy()
    if extended:
        z.extend([F(12,5), F(11,10)])
        rad.extend([4,5,5,5])
        ell.extend([0,1,1,1])
        mag.extend([0,-1,0,1])
    nr=len(z); ns=len(rad); spin=2*ns
    radial_l=[ell[rad.index(i)] for i in range(nr)]
    p = [[(F(1), n), (-F(1,radius**4), n+4)] for n in [1]+[2]*(nr-1)]
    dp = [[(a*n, n-1) for a,n in poly] + [(-a*zi,n) for a,n in poly]
          for poly,zi in zip(p,z)]

    @lru_cache(None)
    def mom(n,a):
        # Exact polynomial coefficients and outward-rounded exponentials.
        assert n >= 0
        poly = sum((a*radius)**i/factorial(i) for i in range(n+1))
        return interval(F(factorial(n))/a**(n+1))*(1-iv.exp(-interval(a*radius))*interval(poly))

    @lru_cache(None)
    def tri(i,a,j,b):
        return interval(F(factorial(j))/b**(j+1))*(mom(i,a) - sum(
            interval(b**k/factorial(k))*mom(i+k,a+b) for k in range(j+1)))

    def one(left,right,d,a):
        return sum(interval(c)*mom(n+d,a) for c,n in polys(left,right))

    zeros = lambda shape: np.full(shape, iv.mpf(0), dtype=object)
    h, s, t = (zeros((nr,nr)) for _ in range(3))
    for i,j in product(range(nr),repeat=2):
        if radial_l[i]!=radial_l[j]:
            continue
        a=z[i]+z[j]
        s[i,j]=one(p[i],p[j],0,a)
        h[i,j]=one(dp[i],dp[j],0,a)/2 - 4*one(p[i],p[j],-1,a)
        if radial_l[i]:
            h[i,j]+=one(p[i],p[j],-2,a)
    for i in range(nr):
        t[i,i]=iv.mpf(1)
        for j in range(i):
            t[:,i]-=t[:,j]*(t[:,j]@s[:,i])
        t[:,i]=[v/iv.sqrt(t[:,i]@s@t[:,i]) for v in t[:,i]]
    h=t.T@h@t

    @lru_cache(None)
    def radial(i,j,k,l,L):
        a,b=z[i]+z[j],z[k]+z[l]
        return sum(interval(u*v)*(tri(n-L-1,a,m+L,b)+tri(m-L-1,b,n+L,a))
                   for u,n in polys(p[i],p[j]) for v,m in polys(p[k],p[l]))

    er=zeros((ns,)*4)
    for i,j,k,l in product(range(ns),repeat=4):
        for L in range(3):
            weight=angular(tuple(ell),tuple(mag),i,j,k,l,L)
            if weight != 0:
                er[i,j,k,l]+=weight*radial(rad[i],rad[j],rad[k],rad[l],L)
    full_t=zeros((ns,ns))
    for i,j in product(range(ns),repeat=2):
        if mag[i]==mag[j]:
            full_t[i,j]=t[rad[i],rad[j]]
    for axis in range(4):
        er=np.moveaxis(np.tensordot(full_t.T,er,axes=(1,axis)),0,axis)
    from itertools import combinations
    pair=list(combinations(range(spin),2))
    hs=zeros((spin,spin))
    v=zeros((len(pair),len(pair)))
    for i,j in product(range(spin),repeat=2):
        if i%2==j%2 and mag[i//2]==mag[j//2]:
            hs[i,j]=h[rad[i//2],rad[j//2]]
    for a,(i,j) in enumerate(pair):
        for b,(k,l) in enumerate(pair):
            if i%2==k%2 and j%2==l%2:
                v[a,b]+=er[i//2,k//2,j//2,l//2]
            if i%2==l%2 and j%2==k%2:
                v[a,b]-=er[i//2,l//2,j//2,k//2]
    def round_matrix(mat):
        mid=np.array([[round(float(x.mid)*SCALE) for x in row] for row in mat])
        assert (mid==mid.T).all()
        err=max(upper_abs(x-interval(F(int(y),SCALE))) for x,y in zip(mat.flat,mid.flat))
        assert err <= F(1,SCALE)
        return mid.tolist()
    return dict(R=radius,scale=SCALE,h=round_matrix(hs),v=round_matrix(v),
                max_entry_error='1/1000000000000',mag=mag,ell=ell,
                basis=f"Dirichlet radial orbitals per orbitals.basis(extended={extended}); full p shells, Gram-Schmidt, unrotated s functions.")

if __name__=='__main__':
    extended='--20' in sys.argv
    prefix='integrals20' if extended else 'integrals'
    for radius in (25,12,16,20):
        (ROOT/f'{prefix}_R{radius}.json').write_text(json.dumps(build(radius,extended),separators=(',',':'))+'\n')
        print(radius,flush=True)
