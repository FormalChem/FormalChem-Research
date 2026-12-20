"""Recompute trace/Schur comparisons directly from oriented walks and exact rationals."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb,prod
import json
from random import Random
import sympy as sp
from finite_charts import integer_quintic
from certify import chart


def run():
    rng=Random(991228)
    for n in (1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16):
        # Direct weak-composition sum; symmetric slot values are computed once.
        roots=(1,3,5)
        C=comb(n+3,3)
        powers=[tuple(r**(4*k) for k in range(n+1)) for r in roots]
        comps=[(a,b,c,n-a-b-c) for a in range(n+1) for b in range(n-a+1) for c in range(n-a-b+1)]
        assert len(comps)==C
        cache={}
        def W(*idx):
            key=tuple(sorted(idx))
            if key not in cache:
                cache[key]=Q(sum(prod(powers[i][s] for i,s in zip(key,t)) for t in comps),C)-prod(roots[i] for i in key)**n
            return cache[key]
        P=integer_quintic(roots,n)
        for _ in range(3):
            B=sp.zeros(3)
            for i in range(3):
                for j in range(i+1):
                    B[i,j]=B[j,i]=rng.choice([-3,-2,-1,1,2,3])
            p=[B[0,1]**2,B[0,2]**2,B[1,2]**2]
            tau=B[0,1]*B[0,2]*B[1,2]
            z=sp.Matrix(B.diagonal()).T
            v=sp.Matrix([W(i,i,*[j for j in range(3) if j!=i]) for i in range(3)])
            M=sp.zeros(3)
            c=0
            for e,(i,j) in enumerate(((0,1),(0,2),(1,2))):
                M[i,i]+=p[e]*W(i,i,i,j)
                M[j,j]+=p[e]*W(i,j,j,j)
                M[i,j]=M[j,i]=p[e]*W(i,i,j,j)/2
                c+=p[e]*M[i,j]+v[3-i-j]*prod(p)/p[e]
            tr=sum(W(*idx)*prod(B[i,j] for i,j in zip(idx,idx[1:]+idx[:1])) for idx in product(range(3),repeat=4))
            assert tr==4*(z.dot(M*z)+2*tau*v.dot(z)+c)
            val=sum(coeff*prod(x**d for x,d in zip(p,k)) for k,coeff in P.items())
            assert val==16*C**4*M.det()*(c-prod(p)*v.dot(M.inv()*v))
            assert val>=0
        for order in permutations(range(3)):
            xx,yy,zz=(2,5,7)
            a=[0]*3
            a[order[0]],a[order[1]],a[order[2]]=xx+yy+zz,yy+zz,zz
            for k in P:
                assert prod(t**i for t,i in zip(a,k))==sum(v*xx**i*yy**j*zz**l for (i,j,l),v in chart(k,order).items())
        print(json.dumps(dict(n=n,exact=True,walks=81,symmetric_matrices=3,weak_compositions=C,
                              identity="integer chart input = 16*binom(n+3,3)^4*(c det M - xyz v' adj(M) v)")),flush=True)
if __name__=='__main__':run()
