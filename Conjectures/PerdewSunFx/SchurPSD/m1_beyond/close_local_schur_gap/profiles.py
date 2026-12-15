"""Unit-mass radial laws in R^3, with angular Fourier convention sinc(k r)."""
from dataclasses import dataclass
import numpy as np
from scipy.special import ndtr, erf, spherical_jn

PI=np.pi
GAUSS=(2*PI)**-1.5

@dataclass(frozen=True)
class Law:
    kind: str
    r: float
    d: float=0.

    def density(self, u):
        u=np.asarray(u)
        r,d=self.r,self.d
        if self.kind=="gauss":
            return GAUSS/r**3*np.exp(-.5*(u/r)**2)
        if self.kind=="exp2":
            x=r*u
            return r**3/(64*PI)*(1+x+x*x/3)*np.exp(-x)
        if self.kind=="ball2":
            x=np.minimum(u/(2*r),1.)
            return 3/(4*PI*r**3)*(1-x)**2*(1+x/2)
        if self.kind=="shell":
            ur=u*r/d**2
            stable=-np.expm1(-2*ur)/np.where(ur==0,1,2*ur)
            return GAUSS/d**3*np.exp(-.5*((u-r)/d)**2)*np.where(ur==0,1,stable)
        # Difference of two normal interval probabilities. Choose the upper
        # tail representation at large u to avoid subtracting numbers near 1.
        a=u/d
        b=2*r/d
        diff=ndtr(b-a)+ndtr(-b-a)-2*ndtr(-a)
        zero=(1-np.exp(-.5*b*b))*2/np.sqrt(2*PI)/d
        return np.where(u==0,zero,diff/np.where(u==0,1,u))/(8*PI*r*r)

    def ft(self,k):
        r,d=self.r,self.d
        if self.kind=="gauss":
            return np.exp(-.5*(r*k)**2)
        if self.kind=="exp2":
            return (1+(k/r)**2)**-4
        if self.kind=="ball2":
            x=k*r
            ratio=3*spherical_jn(1,x)/np.where(x==0,1,x)
            return np.where(x==0,1.,ratio)**2
        b=np.sinc(k*r/PI)
        return (b if self.kind=="shell" else b*b)*np.exp(-.5*(d*k)**2)

    def energy(self):
        r,d=self.r,self.d
        if self.kind=="gauss": return np.sqrt(2/PI)/r
        if self.kind=="ball2": return 6/(5*r)
        if self.kind=="exp2": return 5*r/16
        if self.kind=="shell": return erf(r/(np.sqrt(2)*d))/r
        return (2*r*erf(np.sqrt(2)*r/d)+d*np.sqrt(2/PI)*np.expm1(-2*(r/d)**2))/(2*r*r)

def dictionaries(rich):
    lengths=np.geomspace(.022,1.55,16+5*rich)
    diag=([Law("gauss",r) for r in lengths]+[Law("exp2",1/r) for r in lengths]+
          [Law("ball2",r) for r in np.geomspace(.04,2.25,18+9*rich)]+
          [Law("pair",r,max(.002,w*r)) for r in np.geomspace(.025,2.,18+6*rich)
           for w in (.045,.18)])
    radii=np.unique(np.r_[np.geomspace(.005,.16,7+3*rich),
                           np.linspace(.18,1.85,28+18*rich),np.linspace(1.95,3.,6)])
    off=[Law("shell",r,max(.003,w*r)) for r in radii for w in (.05,.17)]
    off.extend(Law("gauss",r) for r in lengths)
    return diag,off
