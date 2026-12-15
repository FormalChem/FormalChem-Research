"""Exact Hylleraas Rayleigh quotient for the neutral-helium cap."""
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial

A = Q(9,5)
S = {(1,0,0):Q(1)}
T = {(0,1,0):Q(1)}
U = {(0,0,1):Q(1)}
ONE = {(0,0,0):Q(1)}
MONOMIALS = ((0,0,0),(0,0,1),(0,0,2),(1,0,0),(1,0,1),(0,2,0),(2,0,0),(0,2,1))


def add(*polys):
    result = defaultdict(Q)
    for p in polys:
        for powers,coefficient in p.items():
            result[powers] += coefficient
    return {powers:val for powers,val in result.items() if val}


def mul(*polys):
    result = ONE
    for p in polys:
        next_result = defaultdict(Q)
        for i,c in result.items():
            for j,d in p.items():
                next_result[tuple(a+b for a,b in zip(i,j))] += c*d
        result = next_result
    return result


def scale(poly,value):
    return {p:c*value for p,c in poly.items() if c*value}


def derivative(poly, axis):
    result = {}
    for powers,value in poly.items():
        exponent = powers[axis]
        if exponent:
            shifted = list(powers)
            shifted[axis] -= 1
            result[tuple(shifted)] = value*exponent
    return result


def integrate(poly):
    result = Q(0)
    for (i,j,k),c in poly.items():
        if j%2:
            continue
        assert min(i,j,k) >= 0
        result += c*Q(2*factorial(i+j+k+2),(j+1)*(j+k+2))/(2*A)**(i+j+k+3)
    return result


S2_T2 = add(mul(S,S),scale(mul(T,T),-1))
JACOBIAN = mul(S2_T2,U)
POTENTIAL_TIMES_JACOBIAN = add(scale(mul(S,U),-8),S2_T2)
SU_CROSS = scale(mul(S,add(mul(U,U),scale(mul(T,T),-1))),2)
TU_CROSS = scale(mul(T,add(mul(S,S),scale(mul(U,U),-1))),2)


def forms(p,q):
    ds = lambda z: add(derivative(z,0),scale(z,-A))
    ps,pt,pu = ds(p),derivative(p,1),derivative(p,2)
    qs,qt,qu = ds(q),derivative(q,1),derivative(q,2)
    grad = mul(JACOBIAN,add(mul(ps,qs),mul(pt,qt),mul(pu,qu)))
    grad = add(grad,scale(mul(SU_CROSS,add(mul(ps,qu),mul(pu,qs))),Q(1,2)),
               scale(mul(TU_CROSS,add(mul(pt,qu),mul(pu,qt))),Q(1,2)))
    pq = mul(p,q)
    return integrate(add(grad,mul(POTENTIAL_TIMES_JACOBIAN,pq))),integrate(mul(JACOBIAN,pq))


def propose():
    import numpy as np
    from scipy.linalg import eigh
    polys = [{m:Q(1)} for m in MONOMIALS]
    entries = np.array([[forms(p,q) for q in polys] for p in polys],dtype=float)
    levels,vectors = eigh(entries[:,:,0],entries[:,:,1])
    eigenvector = vectors[:,0]/vectors[0,0]
    candidate = [Q(round(x*10000),10000) for x in eigenvector]
    print("trial proposal",levels[0],candidate)


if __name__ == "__main__":
    import sys
    if "--propose" in sys.argv:
        propose()
    else:
        candidate = list(map(Q,sys.argv[1:]))
        assert len(candidate) == len(MONOMIALS)
        p = dict(zip(MONOMIALS,candidate))
        h,norm = forms(p,p)
        threshold = Q("-2.903")
        assert norm > 0 and h < threshold*norm
        print(dict(status="exact",alpha=str(A),coefficients=list(map(str,candidate)),
                   rayleigh=str(h/norm),rayleigh_decimal=float(h/norm),cap=str(threshold)))
