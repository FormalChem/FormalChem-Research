"""Two-body Z=4 Temple estimate and a relative three-body ionization gap."""
import sys
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from math import isqrt
import numpy as np
from scipy.linalg import eigh
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'stage5_he3_verify_probe'))
import verify as hy
from gmpy2 import mpq as Q
from flint import arb,ctx

def ceilroot(a):
    m=10**16
    return F(1+isqrt(int(a.numerator*m*m//a.denominator)),m)

def pair_core(degree=5):
    ctx.prec=192
    a=Q(39,10)
    terms=[(i,j,k) for i,j,k in product(range(degree+1),repeat=3) if i+j+k<=degree and j%2==0]
    def image(p):
        return hy.add(hy.image(p,a),hy.mul({(1,0,1):-8},p))
    polys=[{m:Q(1)} for m in terms]
    A,B=[np.array([[float(hy.integrate(hy.mul(f,g),a)) for f in polys] for g in maps])
         for maps in [[image(f) for f in polys],[hy.mul(hy.D,f) for f in polys]]]
    assert np.array_equal(A,A.T)
    v=eigh(A,B)[1][:,0]
    p={k:Q(round(10**10*x/v[0]),10**10) for k,x in zip(terms,v)}
    psi=hy.mul(p,hy.D)
    norm=hy.integrate(hy.mul(p,psi),a)
    E=hy.integrate(hy.mul(p,image(p)),a)/norm
    residual=hy.add(image(p),hy.scale(psi,-E))
    var=hy.combine([v/norm for v in hy.square_terms(hy.mul(residual,residual),a)])
    vlo,vhi=hy.enclosure(var,18)
    assert 0<vlo<=vhi and E < -10
    def moment(k):
        return hy.integrate(hy.mul(hy.mul(psi,p),{(k,0,0):1}),a)/norm
    mu=moment(1)
    out=dict(degree=degree,exponent=str(a),terms=[[i,j,k,str(x)] for (i,j,k),x in p.items()],mean=str(E),
             variance_interval=list(map(str,[vlo,vhi])),separator=-10,s_mean=str(mu),s_variance=str(moment(2)-mu*mu),
             lower=str(E-vhi/(-10-E)))
    return out

def penalized(pair,c,cap):
    E,mu,var,v=[F(pair[key]) for key in ['mean','s_mean','s_variance']]+[F(pair['variance_interval'][1])]
    b=-10-cap
    assert b>E
    return E-c*mu-(ceilroot(v)+c*ceilroot(var))**2/(b-E)

def barta(q,start):
    # u=(r-start) exp(-lambda(r-start)). sqrt(lambda/q) rational.
    return max((-q*q*t**4/2-q*(1-t)**2/start,t) for j in range(1,201) for t in [F(j,200)])

def ims_grid(a,b,cost,eps,steps=1024):
    # Piecewise linear angle. Each segment consumes dx >= dtheta/sqrt(2(eps+c sin^2 theta_left)).
    ctx.prec=192
    width=arb(0)
    for i in range(steps):
        dt=arb.pi()/(2*steps)
        width+=dt/(2*(arb(str(eps))+arb(str(cost))*(i*dt).sin()**2)).sqrt()
    lo,hi=map(lambda x:F(str(x)),hy.enclosure(width,15))
    return lo,hi

def add_trial(b):
    # Dirichlet s wave on (b,infinity). Integral 1/(b+x) via Cauchy with a polynomial in 2 alpha x.
    from math import factorial
    from flint import fmpq_mat
    def trial(alpha):
        m=[F(factorial(2+j),2) for j in range(26)]
        n=10
        M=fmpq_mat([[str(b*m[i+j]+m[i+j+1]/(2*alpha)) for i in range(n)] for j in range(n)])
        y=fmpq_mat([[str(t)] for t in m[:n]])
        A=M.solve(y)
        v=F(str((y.transpose()*A)[0,0]))
        return v-alpha*alpha/2,alpha,[str(A[j,0]) for j in range(n)]
    return max(trial(F(i,100)) for i in range(5,42))

def ionization(E2,U):
    choices=[]
    for a in map(F,['5/2','3','7/2','4','9/2','5']):
        ext,t=barta(F(4),a)
        for b in range(7,17):
            gap,alpha,coeff=add_trial(F(b))
            c=F((E2+ext-U-gap)*1000//1,1000)
            if c<=0: continue
            # Proposal only. The selected width and penalties are rechecked in Arb.
            angles=np.arange(1024)*np.pi/2048
            f=float(c)*np.sin(angles)**2
            left=0.;right=.2
            for _ in range(40):
                d=(left+right)/2
                if (np.pi/2048/np.sqrt(2*(d+f))).sum()>b-float(a):left=d
                else:right=d
            eps=F(1+int(right*1e10),10**10)
            bound=min(z+n*(ext-c)-3*eps-U for n,z in [(1,E2),(2,F(-8)),(3,F(0))])
            assert bound>=gap-3*eps
            choices.append((gap-3*eps,a,b,c,eps,t,alpha,coeff))
    g,a,b,c,eps,t,alpha,coeff=max(choices)
    w=ims_grid(a,b,c,eps)
    assert w[1]<b-a
    return dict(gap=g,a=a,b=b,c=c,eps=eps,barta_sqrt_ratio=t,barta_floor=barta(F(4),a)[0],
                width_interval=w,steps=1024,alpha=alpha,polynomial=coeff,addition_gain=g+3*eps)

if __name__=='__main__':
    pair=pair_core()
    print('pair',float(F(pair['lower'])),pair['variance_interval'],float(F(pair['mean'])),flush=True)
    gi=ionization(F(pair['lower']),F('-14.6301238199'))
    print('gap',float(gi['gap']),gi)
