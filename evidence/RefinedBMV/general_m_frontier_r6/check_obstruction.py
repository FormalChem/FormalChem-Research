"""Exact confluent determinants and finite-grid negative subspaces for the raw kernel."""
from fractions import Fraction as Q
from itertools import product
from math import factorial,prod
from spectral_bounds import endpoint,exp_bounds,DEN
from check_grid import positive_definite
import json

def elimination(a):
    l=len(a)
    a=[r[:] for r in a]
    lower=[[Q(i==j) for j in range(l)] for i in range(l)]
    piv=[]
    for i in range(l):
        p=a[i][i]
        assert p
        piv.append(p)
        for j in range(i+1,l):
            lower[j][i]=a[i][j]/p
        for j,k in product(range(i+1,l),repeat=2):
            a[j][k]-=lower[j][i]*lower[k][i]*p
    return lower,piv

def exact_test(d):
    # Enclose the simplex mean; subtracting its balanced rank-one term
    # can only increase the negative index.
    a=[[0]*d for _ in range(d)]
    errors=[[0]*d for _ in range(d)]
    for i,j in product(range(d),repeat=2):
        el,eu=exp_bounds(Q(i+j,4))
        wl,wu=endpoint(tuple(sorted((0,0,i,j))),'inf')
        lo,hi=wl+Q(el,DEN),wu+Q(eu,DEN)
        a[i][j]=(lo+hi)/2
        errors[i][j]=(hi-lo)/2
    L,D=elimination(a)
    ids=[i for i,p in enumerate(D) if p<0]
    neg=[]
    for ix in ids:
        v=[Q(0)]*d
        for j in reversed(range(d)):
            v[j]=int(j==ix)-sum(v[k]*L[k][j] for k in range(j+1,d))
        neg.append(v)
    radius=[[sum(abs(u[i]*v[j])*errors[i][j] for i,j in product(range(d),repeat=2)) for v in neg] for u in neg]
    assert all(-D[ix]>sum(r) for ix,r in zip(ids,radius))
    return dict(d=d,log_spectra=list(range(d)),fixed_anchors=[0,0],raw_negative_index_at_least=len(ids))

if __name__=='__main__':
    for k in range(1,14):
        h=[[Q(6,factorial(i+j+3)) for j in range(k)] for i in range(k)]
        det=prod(elimination(h)[1])
        expected=(-1)**(k*(k-1)//2)*6**k*prod(Q(factorial(i),factorial(k+i+2)) for i in range(k))
        assert det==expected
    print(json.dumps(dict(exact_confluent_determinants_checked=13,residual=0)))
    for d in (4,5):
        print(json.dumps(exact_test(d)))
