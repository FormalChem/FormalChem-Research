"""Floating proposal only; ball_trial.py integrates the rounded vector exactly."""
import json
from math import comb
from pathlib import Path

HERE=Path(__file__).resolve().parent


def monomial(i,j,k):
    terms={}
    for p in range(i+1):
        for q in range(j+1):
            key=(p+q,i+j-p-q,k)
            terms[key]=terms.get(key,0)+comb(i,p)*comb(j,q)*(-1)**(j-q)
    return {k:v for k,v in terms.items() if v}


def propose():
    import numpy as np
    from ball_trial import diff
    a,k=8,12
    x,w=np.polynomial.legendre.leggauss(36)
    z=(x+1)/2
    r,s,v=np.broadcast_arrays(a*z[:,None,None],a*z[:,None,None]*z[None,:,None],z[None,None,:])
    u=r-s+2*s*v
    weight=(r*s*u*a*r*2*s*w[:,None,None]*w[None,:,None]*w[None,None,:]/8)**0.5
    env=(1-r/a)**k*(1-s/a)**k*weight
    ar,as_=-k/(a-r),-k/(a-s)
    br,bs=k*(k-1)/(a-r)**2,k*(k-1)/(a-s)**2
    cr,cs=(r*r+u*u-s*s)/(2*r*u),(s*s+u*u-r*r)/(2*s*u)
    powers={(p,q,t):r**p*s**q*u**t for p in range(6) for q in range(6-p) for t in range(6-p-q)}
    def ev(poly):
        return sum(c*powers[key] for key,c in poly.items())
    modes=[(i,j,n-i-j) for n in range(6) for i in range(n+1) for j in range(0,n-i+1,2)]
    basis,images=[],[]
    for i,j,t in modes:
        p=monomial(i,j,t)
        pr,ps,pu=[diff(p,l) for l in range(3)]
        v=ev(p)
        kinetic=-(ev(diff(pr,0))+ev(diff(ps,1))+2*ev(diff(pu,2))+
                  2*ar*ev(pr)+2*as_*ev(ps)+(br+bs)*v)/2
        kinetic-=(ev(pr)+ar*v)/r+(ev(ps)+as_*v)/s+2*ev(pu)/u
        kinetic-=cr*(ev(diff(pr,2))+ar*ev(pu))+cs*(ev(diff(ps,2))+as_*ev(pu))
        basis.append((env*v).ravel())
        images.append((env*(kinetic+(-2/r-2/s+1/u)*v)).ravel())
    b=np.array(basis)
    residual=np.array(images)+2.903724*b
    chol=np.linalg.cholesky(b@b.T)
    inv=np.linalg.inv(chol)
    values,vectors=np.linalg.eigh(inv@(residual@residual.T)@inv.T)
    coeff=inv.T@vectors[:,0]
    ints=np.rint(coeff/coeff[0]*10**9).astype(int)
    # Save only the integer wavefunction for the separate exact check.
    out=dict(a=a,k=k,denominator=10**9,terms=[[i,j,t,int(v)] for (i,j,t),v in zip(modes,ints)])
    HERE.joinpath("trial_coefficients.json").write_text(json.dumps(out,indent=2)+"\n")
    print("proposal quadrature mean squared residual",values[0])


if __name__=="__main__":
    propose()
