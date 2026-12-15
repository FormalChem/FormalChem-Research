"""Affine cuts on the scale-only pair marginal from actual three-dimensional triangles.

Put a middle vertex at y, and endpoints on its sphere of radius 1/s separated
by ell/s, 0<ell<=2. Average translations and Haar rotations. For marks A at
the endpoints and B at the middle (intervals of a/s), the two short edges
earn p if both their marks match. The long A-A edge costs L*p. The price
of such a triangle is at most cA*(A0+A2)+cB*B1 when cA+cB>=1,
2*cA+cB>=h and cA,cB>=0. For two short matches the rank-one Gram
inequality gives h=max_{0<=x<=1}(1+sqrt(x)-L*x). With only pair Schur
PSD one gets h=max_{0<=x<=1}(sqrt(2+2*x)-L*x). A missing endpoint
leaves at most one short match. Every other mask pattern has nonpositive
score or is covered by these cases, including overlapping A and B.

Integration over s^4 ds/s gives a signed pair cut on p=|gamma_xy|^2/(rho_x*rho_y).
The density-only cost is (2*cA*I_A+cB*I_B)*int a^4, I_J=int_J z^-5 dz.
The radial density of the orientation-averaged displacement is the uniform
sphere. Its dilation integral at edge length ell/s is ell^4/(4*pi*r^7).
Thus the cut uses the SAME density-normalized p at short and long edges;
it applies even when the projected pair marginal carries no anchor data.
"""
from functools import lru_cache
import numpy as np
from level_windows import discrete_pairs


def in_window(z,window):
    return (z>=window[0]) & (z<window[1])


def integral(window):
    a,b=window
    return (a**-4-b**-4)/4


def triangle_cap(a,b,penalty,fermion=True):
    l=penalty
    if l<=.5:
        h=2-l
    elif fermion:
        h=1+1/(4*l)
    elif l<1/np.sqrt(2):
        h=l+1/(2*l)
    else:
        h=np.sqrt(2)
    return min(2*c*integral(a)+max(0,1-c,h-2*c)*integral(b) for c in (0,h-1,1))


def numerators(t,u,a,b,ell):
    v=t*u
    a1,a2=in_window(u,a),in_window(v,a)
    short=(a1 & in_window(v,b)).astype(float)+(a2 & in_window(u,b))
    long=(in_window(u/ell,a) & in_window(v/ell,a))*ell**4
    return short,long


def triangle_ray(t,u,a,b,ell,penalty):
    short,long=numerators(t,u,a,b,ell)
    return (short-penalty*long)/(2*np.pi*np.where(u>0,u,1.)**6*triangle_cap(a,b,penalty))


def search(mu=None,t=None,u=None,model=None):
    if model is None:
        mask=(u>0)&(mu>0)
        u,t=u[mask],t[mask]
        weight=mu[mask]/(2*np.pi*u**6)
    @lru_cache(maxsize=None)
    def ordered(a,b):
        if model is not None:
            return model.ordered(a,b)
        return weight@(in_window(u,a)&in_window(t*u,b))
    best=(-np.inf,None)
    best_schur=(-np.inf,None)
    for mid in np.geomspace(.22,1.5,32):
        for width in (.12,.22,.4,.7,1.05):
            a=(mid*np.exp(-width/2),mid*np.exp(width/2))
            for ell in (.5, .8, 1., 1.25, 1.6, 2.):
                aa=(ell*a[0],ell*a[1])
                long=ell**4*ordered(aa,aa)
                for ratio in (.45,.6,.75,.9,1.,1.2,1.6):
                    b=(a[0]*ratio,a[1]*ratio)
                    short=ordered(a,b)+ordered(b,a)
                    for penalty in (.35,.5,.7,1.,2.,4.):
                        numer=short-penalty*long
                        spec=(a,b,ell,penalty)
                        price=numer/triangle_cap(a,b,penalty)
                        if price>best[0]:
                            best=(price,spec)
                        schur=numer/triangle_cap(a,b,penalty,fermion=False)
                        if schur>best_schur[0]:
                            best_schur=(schur,spec)
    return best,best_schur


if __name__=='__main__':
    print(search(*discrete_pairs()))


class BinnedPairs:
    """Rectangle integrals of the saved continuous pair model, with theta=1 isolated."""
    def __init__(self):
        from level_windows import DATA
        with np.load(DATA/'primal_mod.npz') as d:
            self.ts,self.us,p=d['th_edges'],d['u_edges'],d['p_sol']
            self.metadata=(float(d['E_val']),float(d['worst_eig']),float(d['best_rig']))
        n=(len(self.ts)-1)*(len(self.us)-1)
        self.state=p[:n].reshape(len(self.ts)-1,-1)
        i,j=np.nonzero(self.state>0)
        self.ta,self.tb=self.ts[i],self.ts[i+1]
        self.ua,self.ub=self.us[j],self.us[j+1]
        self.values=self.state[i,j]
        self.atom=p[n:n+len(self.us)-1]
        self.gaussian=p[n+len(self.us)-1:]

    def ordered(self,a,b):
        """Integral of (2*pi*u^6)^-1 1_{u in a,theta*u in b} dmu."""
        from scipy.special import expn
        left=np.maximum(np.maximum(self.ua,a[0]),b[0]/self.tb)
        right=np.minimum(np.minimum(self.ub,a[1]),b[1]/self.ta)
        right=np.maximum(right,left)
        switches=np.sort([np.clip(b[0]/self.ta,left,right),np.clip(b[1]/self.tb,left,right)],axis=0)
        breaks=np.stack([left,*switches,right])
        x,y=breaks[:-1],breaks[1:]
        mid=(x+y)/2
        k=self.tb<=b[1]/mid
        l=self.ta>=b[0]/mid
        const=self.tb*k-self.ta*l
        coeff=b[1]*(~k)-b[0]*(~l)
        total=np.sum(2*self.values*(const*(x**-4-y**-4)/4+coeff*(x**-5-y**-5)/5))
        left=max(a[0],b[0])
        right=min(a[1],b[1])
        if right>left:
            x=np.maximum(self.us[:-1],left)
            y=np.maximum(x,np.minimum(self.us[1:],right))
            total+=self.atom@((x**-4-y**-4)/2)
            beta=np.array([1.5,5.,20.])
            total+=self.gaussian@(left**-4*expn(3,beta*left**2)-right**-4*expn(3,beta*right**2))
        return total

    def price(self,spec):
        a,b,ell,penalty=spec
        aa=(a[0]*ell,a[1]*ell)
        return (self.ordered(a,b)+self.ordered(b,a)-penalty*ell**4*self.ordered(aa,aa))/triangle_cap(a,b,penalty)

def optimize_continuous(model):
    from scipy.optimize import differential_evolution
    def unpack(x):
        mid,ratio,w,z,ell,lam=x
        return ((mid*np.exp(-w/2),mid*np.exp(w/2)),
                (mid*ratio*np.exp(-z/2),mid*ratio*np.exp(z/2)),ell,lam)
    bounds=[(.14,1.1),(.35,2.5),(.06,3.),(.06,3.),(.35,2.),(.3,3.)]
    res=differential_evolution(lambda x:-model.price(unpack(x)),bounds,
                               seed=614,popsize=12,maxiter=160,tol=1e-8,
                               x0=[.3,1.,1.05,1.05,2.,.7],workers=1)
    return -res.fun,unpack(res.x)
