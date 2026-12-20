"""Outward-interval Slater integrals, integer CI inertia and rational finite-basis PQG duals.
Use PYTHONPATH=$HOME/.local/share/fh-conjecture-pylibs OPENBLAS_NUM_THREADS=1 python3 -B certify.py
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product,combinations
from math import factorial,ceil
from pathlib import Path
import json
import numpy as np
from mpmath import iv
from orbitals import basis,spin_integrals,ci_matrix,fci
from pqg import PQG

ROOT=Path(__file__).resolve().parent
UNIT=10**12
iv.dps=75

def interval(x):
    x=F(x);return iv.mpf(x.numerator)/x.denominator

def rational_endpoint(t):
    sign,man,exp,bc=t
    return (-1 if sign else 1)*F(man)*F(2)**exp

def upper_abs(v):
    return max(abs(rational_endpoint(t)) for t in v._mpi_)

def scaled_upper(x):
    return F(ceil(x*UNIT),UNIT)

def polys(p,q):
    return [(a*b,i+j) for a,i in p for b,j in q]

def enclosed(r, beta=None, core=False):
    z=[F(92,25),F(47,50),F(5,2*r),F(3,r)]
    l=[0,0,0,1];ns=[1,2,2,2]
    p=[[(F(1),n),(-F(1,r**4),n+4)] for n in ns]
    dp=[[(a*n,n-1) for a,n in pi]+[(-a*zi,n) for a,n in pi] for pi,zi in zip(p,z)]
    @lru_cache(None)
    def integral(n,a,limit):
        # integral_0^R t^n exp(-a t) dt.
        assert n>=0
        partial=sum((a*limit)**i/factorial(i) for i in range(n+1))
        return interval(F(factorial(n))/a**(n+1))*(1-iv.exp(-interval(a*limit))*interval(partial))
    @lru_cache(None)
    def tri(i,a,j,b):
        limit=1 if core else r
        sub=sum(interval(b**k/factorial(k))*integral(i+k,a+b,limit) for k in range(j+1))
        return interval(F(factorial(j))/b**(j+1))*(integral(i,a,limit)-sub)
    def moment(left,right,shift,a):
        return sum(interval(c)*integral(i+shift,a,r) for c,i in polys(left,right))
    s=np.full((4,4),iv.mpf(0),dtype=object); h=s.copy()
    for i,j in product(range(4),repeat=2):
        if l[i]!=l[j]:
            continue
        a=z[i]+z[j]
        s[i,j]=moment(p[i],p[j],0,a)
        h[i,j]=moment(dp[i],dp[j],0,a)/2-4*moment(p[i],p[j],-1,a)
        if l[i]:
            h[i,j]+=moment(p[i],p[j],-2,a)
        if beta is not None:
            h[i,j]+=(moment(dp[i],dp[j],2,a)/2+(l[i]*(l[i]+1)-1)*s[i,j]/2)/beta
    t=np.full((4,4),iv.mpf(0),dtype=object)
    for i in range(4):
        t[i,i]=iv.mpf(1)
        for j in range(i):
            if l[i]==l[j]:
                t[:,i]-=t[:,j]*(t[:,j]@s[:,i])
        t[:,i]=[v/iv.sqrt(t[:,i]@s@t[:,i]) for v in t[:,i]]
    h=t.T@h@t
    eri=np.full((4,)*4,iv.mpf(0),dtype=object)
    for i,j,k,m in product(range(4),repeat=4):
        for rank in range(3):
            if rank==0:
                weight=F(int(l[i]==l[j] and l[k]==l[m]))
            elif rank==1:
                weight=F(int(l[i]!=l[j] and l[k]!=l[m]),3)
            else:
                weight=F(4*int(all([l[i],l[j],l[k],l[m]])),25)
            if not weight:
                continue
            a,b=z[i]+z[j],z[k]+z[m]
            for c,u in polys(p[i],p[j]):
                for d,v in polys(p[k],p[m]):
                    eri[i,j,k,m]+=interval(c*d*weight)*(tri(u-rank-1,a,v+rank,b)+tri(v-rank-1,b,u+rank,a))
    for axis in range(4):
        eri=np.moveaxis(np.tensordot(t.T,eri,axes=(1,axis)),0,axis)
    return h,eri

def comparator(h,eri,hi,vi):
    hs,v,pairs=spin_integrals(h,eri)
    a=np.rint(hs*UNIT).astype(np.int64);b=np.rint(v*UNIT).astype(np.int64)
    assert (a==a.T).all() and (b==b.T).all()
    herr=max(upper_abs((hi[i//2,j//2] if i%2==j%2 else iv.mpf(0))-interval(F(int(a[i,j]),UNIT)))
             for i,j in product(range(len(hs)),repeat=2))
    verr=F(0)
    for ii,(i,j) in enumerate(pairs):
        for jj,(k,m) in enumerate(pairs):
            val=iv.mpf(0)
            if i%2==k%2 and j%2==m%2:val+=vi[i//2,k//2,j//2,m//2]
            if i%2==m%2 and j%2==k%2:val-=vi[i//2,m//2,j//2,k//2]
            verr=max(verr,upper_abs(val-interval(F(int(b[ii,jj]),UNIT))))
    return a,b,pairs,scaled_upper(herr),scaled_upper(verr)

def positive(mat,shift):
    # Fraction-free Schur elimination. Positive leading pivots characterize SPD.
    a=mat.astype(object)-int(shift)*np.eye(len(mat),dtype=int)
    prev=1
    for k in range(len(a)):
        pivot=a[k,k]
        if pivot<=0:
            return False
        col=a[k+1:,k]
        tail=pivot*a[k+1:,k+1:]-col[:,None]*col
        a[k+1:,k+1:]=tail//prev
        prev=pivot
    return True

def ci_enclose(h,v,n,spin):
    mat,_=ci_matrix(h,v,n,spin_data=spin)
    mat=mat.toarray()
    assert np.issubdtype(mat.dtype,np.integer) and (mat==mat.T).all()
    mid=round(fci(h,v,n)*UNIT)
    step=100
    while not positive(mat,mid-step) or positive(mat,mid+step):
        step*=2
    return F(mid-step,UNIT),F(mid+step,UNIT)

def integers(x,scale):
    return np.rint(x*scale).astype(np.int64).astype(object)

def certified_dual(problem,a,b):
    # All affine maps have common denominator 28*(N-1). D variables are real-symmetric.
    den=len(b)*(problem.n-1)
    exact=lambda x:integers(x,den)
    obj=(np.tensordot(a.astype(object),exact(problem.gamma),axes=2)+
         np.tensordot(b.astype(object),exact(problem.dp),axes=2))
    mu,x=problem.certificate_point
    # Gram factors rounded to integers. Each Z=L L^T is PSD exactly.
    gd=10**8
    coeff=obj*gd**2
    for base,jac in problem.blocks:
        val=base+jac@x
        factor=np.linalg.cholesky(val)
        gram=integers(np.linalg.solve(factor.T,np.eye(len(base)))*np.sqrt(mu),gd)
        z=gram@gram.T
        maps=exact(np.concatenate((base[:,:,None],jac),axis=2))
        coeff-=UNIT*np.tensordot(z,maps,axes=2)
    # Residual linear term tr(B(D-D0)); use a rational Gershgorin lower bound.
    twice_B=np.zeros(b.shape,dtype=object)
    for val,(i,j) in zip(coeff[1:],problem.coordinates):
        twice_B[i,j]=twice_B[j,i]=val*(2 if i==j else 1)
    # Negative diagonal needs its absolute value removed from the row sum.
    gmin=min(twice_B[i,i]+abs(twice_B[i,i])-sum(abs(y) for y in twice_B[i]) for i in range(len(b)))
    trace=problem.trace
    return (F(coeff[0])+F(trace,2)*(gmin-F(sum(twice_B.diagonal()),len(b))))/(UNIT*den*gd**2)

def main():
    rows=[]
    for r in [8,12,16,20,25]:
        h,_,v,_,ell=basis(r)
        hi,vi=enclosed(r)
        a,b,pairs,eh,ev=comparator(h,v,hi,vi)
        for n in [4,5,6]:
            ci_lo,ci_hi=ci_enclose(h,v,n,(a,b,pairs))
            err=n*len(a)*eh+n*(n-1)//2*len(b)*ev
            if n<6:
                model=PQG(ell,n);model.solve(h,v)
                pq_lo=certified_dual(model,a,b)-err
            else:
                pq_lo=ci_lo-err
            row=dict(R=r,N=n,CI_lower=str(ci_lo-err),CI_upper=str(ci_hi+err),
                     PQG_lower=str(pq_lo),PQG_lower_float=float(pq_lo),CI_upper_float=float(ci_hi+err),
                     projected_energy_perturbation_upper=str(err),
                     max_h_entry_error=str(eh),max_antisym_pair_entry_error=str(ev))
            rows.append(row);print(r,n,float(pq_lo),float(ci_hi+err),flush=True)
        (ROOT/'certified_spectra.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':
    main()
