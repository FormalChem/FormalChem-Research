"""Outward interval proof for a two-Gaussian homogeneous test of an actual fit.

The spatial heat-convolution identity integrates the entire Fourier half-line.
For the log-label integral we enclose a rational Newton-Cotes sum with an
analytic Cauchy remainder on each panel, including the complex linear weights.
"""
from fractions import Fraction as F
import json
import numpy as np
from mpmath import iv
from profiles import dictionaries

iv.dps=45
def ivf(r):
    r=F(r)
    return iv.mpf(r.numerator)/r.denominator

STD=[F(3,50),F(9,100)]
CO=[F(9893,10000),F(-1)]
G=(2*iv.pi)**(-ivf(F(3,2)))

def erf(x):
    if x<0: return -erf(-x)
    if x>5:
        return 1+iv.mpf([-1,0])*iv.exp(-x*x)/(x*iv.sqrt(iv.pi))
    # Alternating terms decrease from index 25 on when x<=5.
    y=x
    result=x
    for n in range(1,161):
        y=-y*x*x/n
        result+=y/(2*n+1)
    tail=abs(y*x*x/(161*323))
    return (result+iv.mpf([-1,1])*tail)*2/iv.sqrt(iv.pi)

def center(law,T):
    R=ivf(F.from_float(law.r))
    if law.kind=='gauss': return G/(R*R+T)**ivf(F(3,2))
    if law.kind=='pair':
        var=T+ivf(F.from_float(law.d))**2
        return G*(-iv.expm1(-2*R*R/var))/(2*R*R*iv.sqrt(var))
    if law.kind=='ball2':
        L=2*R
        decay=iv.exp(-L*L/(2*T))
        moments=[iv.sqrt(iv.pi*T/2)*erf(L/iv.sqrt(2*T)),T*(1-decay)]
        for n in range(2,6):
            moments.append((n-1)*T*moments[n-2]-T*L**(n-1)*decay)
        return 3*G/(R**3*T**ivf(F(3,2)))*(moments[2]-3*moments[3]/(4*R)+moments[5]/(16*R**3))
    assert law.kind=='exp2'
    x=R*iv.sqrt(T/2)
    i0=iv.sqrt(iv.pi*T/2)*iv.exp(x*x)*(1-erf(x))
    moments=[i0,T*(1-R*i0)]
    for n in range(2,5): moments.append((n-1)*T*moments[n-2]-R*T*moments[n-1])
    return R**3*G/(16*T**ivf(F(3,2)))*(moments[2]+R*moments[3]+R*R*moments[4]/3)

def main():
    src=np.load('before_after.npz')
    w=src['before']
    kw=json.loads(str(src['kw']))
    di,off=dictionaries(kw['rich'])
    assert np.all(w>=0)
    t=[ivf(x*x) for x in STD]; c=[ivf(x) for x in CO]
    diag=iv.mpf(0)
    for law,weight in zip(di,w):
        if weight:
            diag+=2*ivf(F.from_float(weight))*sum(c[i]*c[j]*center(law,t[i]+t[j]) for i in range(2) for j in range(2))
    woff=w[len(di):].reshape(-1,len(off))
    h=F.from_float(kw['ds'])
    assert h*(len(woff)-1)==5
    rho=F(1,4)
    # |Im s|<=1/4 implies Re(exp(2s))>0; consequently Re(1/var)>0,
    # |var|>=min(t), and |exp(-R^2/(2var))|<=1 throughout the disk.
    nc=[F(i,28350) for i in (989,5888,-928,10496,-4540,10496,-928,5888,989)]
    assert all(sum(wt*F(i,8)**n for i,wt in enumerate(nc))==F(1,n+1) for n in range(10))
    nsub=8
    delta=h/nsub
    frac=delta/(2*rho)
    factor=ivf((1+sum(map(abs,nc)))*frac**10/(1-frac)*delta)
    envelope=2*G*ivf(sum(map(abs,CO))**2/min(STD)**3)
    total=iv.mpf(0); error=iv.mpf(0)
    for l in range(len(woff)-1):
        laws=[]
        for j in np.flatnonzero(woff[l]+woff[l+1]):
            law=off[j]
            left=F.from_float(woff[l,j]);right=F.from_float(woff[l+1,j])
            rad=ivf(F.from_float(law.r if law.kind=='shell' else 0.))
            sd=ivf(F.from_float(law.d if law.kind=='shell' else law.r))
            laws.append((left,right-left,rad**2,sd**2))
        if not laws: continue
        def value(frac):
            s=ivf((l+frac)*h)
            tt=iv.exp(2*s)
            result=iv.mpf(0)
            for left,diff,r2,d2 in laws:
                mass=ivf(left+frac*diff)
                kernel=iv.mpf(0)
                for i in range(2):
                    for j in range(2):
                        var=d2+t[i]+t[j]*tt
                        kernel+=c[i]*c[j]*iv.exp(-r2/(2*var))/(var*iv.sqrt(var))
                result+=mass*kernel
            return 2*G*result/tt
        samples=[value(F(i,8*nsub)) for i in range(8*nsub+1)]
        for j in range(nsub):
            mid=F(2*j+1,2*nsub)
            mm=sum(lf+mid*df+rho*abs(df)/h for lf,df,_,_ in laws)
            error+=factor*envelope*iv.exp(-2*ivf((l+mid)*h-rho))*ivf(mm)
            total+=ivf(delta)*sum(ivf(x)*y for x,y in zip(nc,samples[j*8:j*8+9]))
    res=diag+total+iv.mpf([-1,1])*error
    assert res<ivf(F(-17,10000))
    print('exact Gaussian psi coefficients',list(map(str,CO)),'standard deviations',list(map(str,STD)),'v0 0')
    print('diagonal interval',diag)
    print('off diagonal quadrature',total,'rigorous error',error)
    print('full continuum Rayleigh interval',res)
if __name__=='__main__': main()
