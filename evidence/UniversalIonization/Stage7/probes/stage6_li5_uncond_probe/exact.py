"""Rational Rayleigh quotient by four-cycle contraction, no square roots.
Each geminal C is sum_l (2l+1) P_l(n.n') v_l(r)^T C_l v_l(r').
All C_l are symmetric and v_l lists the raw STO primitives in trial.py.
The component at spin ↑↓↑↓ is (1 - P_13) T (positions 0..3)
with T=sum_{C,D} C(01)D(23) including the reversed pair ordering.
Extend by fermionic signs to other 2+2 spin blocks and by zero elsewhere.
The common factor 2*binom(4,2)*(4*pi)^4 cancels between energy and mass.
"""
from trial import Q,radial,gaunt,CI,basis,small,medium
from search import shared
import numpy as np
import json
import sys
from pathlib import Path
from itertools import product
from math import comb

def raw(ci,cd,scale=10**9):
    # Undo numerical orthogonalization, absorb factors sqrt(2l+1), round once.
    def matrix(w):
        mats=[]
        for a,(s,n) in enumerate(zip(ci.blocks,ci.dims)):
            A=ci.A[a]
            M=A.T@w[s].reshape(n,n)@A/np.sqrt(2*a+1)
            mats.append([[round(scale*float((x+y)/2)) for x,y in zip(r,c)] for r,c in zip(M,M.T)])
        return mats
    return [[matrix(u),matrix(v)] for u,v in zip(*cd)]

def compose(A,B,C):
    return [x@y@z for x,y,z in zip(A,B,C)]

def tr(A,B):
    return sum((2*l+1)*np.sum(x*y.T) for l,(x,y) in enumerate(zip(A,B)))

def quotient(base,coeff):
    b=[[(p,Q(x)) for p,x in group] for group in base]
    s,h,R=radial(b,True)
    n=list(map(len,b))
    W={};J={}
    for a,b in product(range(len(n)),repeat=2):
        if a>b:continue
        f=(2*a+1)*(2*b+1)
        W[a,b]=sum(f*gaunt(a,b,k)*R[a,b,a,b,k].transpose(0,2,1,3)
                     for k in range(b-a,a+b+1,2)).reshape(n[a]**2,n[b]**2)
        J[a,b]=f*R[a,a,b,b,0].reshape(n[a]**2,n[b]**2)
        if a!=b:
            W[b,a]=W[a,b].T
            J[b,a]=J[a,b].T
    def bilinear(T,A,B):
        return sum((A[a].ravel()@K)@B[b].ravel() for (a,b),K in T.items())
    terms=[]
    for pair in coeff:
        uv=tuple([np.array(x,dtype=object) for x in mats] for mats in pair)
        terms.extend([uv,uv[::-1]])
    mass=one=within=between=0
    for (C,D),(F,G) in product(terms,repeat=2):
        CF=compose(C,s,F); DG=compose(D,s,G)
        CG=compose(C,s,G); FD=compose(F,s,D)
        FDG=compose(FD,s,G)
        CGDF=compose(CG,s,[t.T for t in FD])
        m=tr(DG,s)
        mass+=tr(CF,s)*m-tr(CGDF,s)
        one+=4*(tr(CF,h)*m-tr(CGDF,h))
        within+=2*bilinear(W,C,F)*m-4*bilinear(W,C,FDG)
        between+=4*bilinear(J,CF,DG)-2*bilinear(W,CG,FD)
    return mass,one,within,between

def counts(base):
    n=list(map(len,base))
    d=[comb(x+1,2) for x in n]
    q=sum(d)
    # Distinct unordered density-pair labels before accidental equality of powers/exponents.
    labels=comb(q+1,2)+sum(a*comb(t+1,2) for a,t in enumerate(d))
    labels+=sum((a+1)*comb(n[a]*n[b]+1,2) for a in range(len(n)) for b in range(a+1,len(n)))
    distinct=set()
    def density(a,b):
        return {(i+j,Q(x)+Q(y)) for i,x in base[a] for j,y in base[b]}
    def record(L,terms):
        for x in terms:
            for y in terms:
                distinct.add((L,*sorted([x,y])))
    record(0,set.union(*(density(a,a) for a in range(len(n)))))
    for a,b in product(range(len(n)),repeat=2):
        for L in range(abs(a-b),a+b+1,2):
            record(L,density(a,b))
    return dict(independent_pair_coefficients_per_geminal=q,
                two_electron_radial_integral_labels=labels,unique_radial_coulomb_integrals=len(distinct),
                unique_overlap_moments=len({(i+j+2,Q(x)+Q(y)) for g in base for i,x in g for j,y in g}))

target=Q(-374851,50000)
def record(base,coeff):
    base=[[(p,str(Q(str(z)))) for p,z in g] for g in base]
    m,o,w,j=quotient(base,coeff)
    e=(o+w+j)/m
    print(list(map(len,base)),len(coeff),float(e),float(target-e),counts(base))
    return dict(basis=base,integer_geminals=coeff,energy=str(e),numerator=str(e.numerator),
                denominator=str(e.denominator),Ha=float(e),mass=str(m),one_body=str(o),
                coulomb_within_minus_cycle_edges=str(w),coulomb_between_minus_cycle_diagonals=str(j),
                target_minus_energy=str(target-e),passes=(m>0 and e<=target),**counts(base))

def trial(base,rank=1,scale=10**9):
    ci=CI(base)
    e,cd,it=ci.optimize()
    if rank>1:e,cd,it=ci.optimize(rank,cd)
    print('floating',e,it)
    return record(base,raw(ci,cd,scale))

if __name__=='__main__':
    for z in [small,medium]:
        for k in [1,2]:trial(basis(z),k)
