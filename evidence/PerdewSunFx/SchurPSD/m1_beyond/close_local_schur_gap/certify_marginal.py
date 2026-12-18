"""Enclose E, A and a single offending M(r) for the pre-crossing binary measure."""
import json
from fractions import Fraction as F
from mpmath import iv
import numpy as np
from profiles import dictionaries
from certify_direction import ivf, erf, G

def energy(law):
    R=ivf(F.from_float(law.r));d=ivf(F.from_float(law.d))
    if law.kind=='gauss': return iv.sqrt(2/iv.pi)/R
    if law.kind=='exp2': return 5*R/16
    if law.kind=='ball2': return 6/(5*R)
    if law.kind=='shell': return erf(R/(iv.sqrt(2)*d))/R
    return (2*R*erf(iv.sqrt(2)*R/d)+d*iv.sqrt(2/iv.pi)*iv.expm1(-2*(R/d)**2))/(2*R**2)

def diagonal(law,u):
    R=ivf(F.from_float(law.r));d=ivf(F.from_float(law.d))
    if law.kind=='gauss': return G/R**3*iv.exp(-(u/R)**2/2)
    if law.kind=='exp2':
        x=u*R
        return R**3/(64*iv.pi)*(1+x+x*x/3)*iv.exp(-x)
    if law.kind=='ball2':
        if u>=2*R: return iv.mpf(0)
        assert u<2*R
        x=u/(2*R)
        return 3/(4*iv.pi*R**3)*(1-x)**2*(1+x/2)
    c=iv.sqrt(2)*d
    return (erf(u/c)-(erf((u-2*R)/c)+erf((u+2*R)/c))/2)/(8*iv.pi*R**2*u)

def main():
    src=np.load('before_after.npz')
    w=src['before']
    kw=json.loads(str(src['kw']))
    di,off=dictionaries(kw['rich'])
    assert np.all(w>=0)
    h=F.from_float(kw['ds'])
    rad=ivf(F(48137,10**6))
    A=iv.mpf(0);E=iv.mpf(0);M=iv.mpf(0)
    for law,weight in zip(di,w):
        if weight:
            x=ivf(F.from_float(weight))
            A+=2*x; E+=x*energy(law); M+=2*x*diagonal(law,rad)
    ws=w[len(di):].reshape(-1,len(off))
    assert h*(len(ws)-1)==5
    rho=F(1,16);sub=32;delta=h/sub
    frac=delta/(2*rho)
    nc=[F(i,28350) for i in (989,5888,-928,10496,-4540,10496,-928,5888,989)]
    assert all(sum(wt*F(i,8)**n for i,wt in enumerate(nc))==F(1,n+1) for n in range(10))
    factor=ivf(delta*(1+sum(map(abs,nc)))*frac**10/(1-frac))
    err=iv.mpf(0)
    # On |Im s|<=rho, the displaced heat factor has modulus <=
    # exp((R/d)^2 sin(rho)^2/(2*cos(2*rho))) by maximizing the real quadratic in |u|.
    assert iv.exp(400*iv.sin(ivf(rho))**2/(2*iv.cos(ivf(2*rho))))<3
    def shell(y,R,d):
        if R==0: return G/d**3*iv.exp(-(y/d)**2/2)
        x=2*y*R/d**2
        return G/d**3*iv.exp(-((y-R)/d)**2/2)*(-iv.expm1(-x))/x
    for l in range(len(ws)-1):
        active=[]
        for j in np.flatnonzero(ws[l]+ws[l+1]):
            left=F.from_float(ws[l,j]);diff=F.from_float(ws[l+1,j])-left
            law=off[j]
            R=F.from_float(law.r if law.kind=='shell' else 0.)
            d=F.from_float(law.d if law.kind=='shell' else law.r)
            # Binary multiplication to build d=.05*R can round slightly down.
            # Use the actual ratio in the complex bound when it exceeds 20.
            mag=iv.exp(ivf((R/d)**2)*iv.sin(ivf(rho))**2/(2*iv.cos(ivf(2*rho))))
            assert mag<3
            active.append((left,diff,ivf(R),ivf(d)))
            av=ivf(h*(left+diff/2))
            M+=av*shell(rad,ivf(R),ivf(d))
            def integral(p):
                z=-p*ivf(h)
                leftint=iv.expm1(z)/(-p)
                rightint=(iv.exp(z)*z-iv.expm1(z))/(ivf(h)*p**2)
                return iv.exp(z*l)*(ivf(left)*leftint+ivf(diff)*rightint)
            A+=integral(3)+integral(4);E+=integral(3)*energy(law)
        if not active: continue
        def at(fr):
            s=ivf(h*(l+fr));y=rad*iv.exp(s)
            return iv.exp(-4*s)*sum(ivf(a+fr*b)*shell(y,R,d) for a,b,R,d in active)
        samples=[at(F(i,8*sub)) for i in range(8*sub+1)]
        for j in range(sub):
            mid=F(2*j+1,2*sub)
            env=3*G*iv.exp(-4*ivf(h*(l+mid)-rho))*sum(ivf(a+mid*b+rho*abs(b)/h)/d**3 for a,b,R,d in active)
            err+=factor*env
            M+=ivf(delta)*sum(ivf(x)*y for x,y in zip(nc,samples[8*j:8*j+9]))
    M+=iv.mpf([-1,1])*err
    assert M>ivf(F(1001,1000)) and E/M<ivf(F('1.09243721447384'))
    print('A',A,'E',E)
    print('M(0.048137)',M,'quadrature_error',err)
    print('upper on energy after any feasible uniform rescaling', (E/M).b)
if __name__=='__main__': main()
