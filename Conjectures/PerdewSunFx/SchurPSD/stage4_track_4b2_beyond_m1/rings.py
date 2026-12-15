"""Homogeneous, smooth three-point determinant windows for projections.

Fix a scale s and a random orientation e. Given anchor x, sample y,z with
densities F=s³ phi_w(s(y-x)-e), H=s³ phi_w(s(z-x)+d e) (unit Gaussians
with standard deviation w). Marks A,B,C are log-Gaussians of a_i/s with
centers a,b,b and log-width v, a_i=rho_i^(1/3). They vanish in vacuum.
Use normalized p_ij and signed cyclic r of gates.py, with zeros in vacuum.
Apply dual_triangle and integrate against F H dy dz s^4 dx dlog(s)/I.
The price of each singleton is its -4 moment. The D3 multiplier is A B C.
The Jordan multiplier (1-delta) A B C only cancels part of the ring.

The SAME cyclic tensor occurs in both shells, including their overlap.
With v_x=P(.,x)/sqrt(rho_x), f=F B/rho_y, g=H B/rho_y, the remaining
2 delta A R(f,g) is bounded above by delta A/2 int (f+g)^2 |v_x|².
This is the projection marginal plus two squared norms in gates.py.
The mixed F H term must be included. Angular averaging F,H gives the
two short sides. Convolution gives the long side. Products of Gaussians
give all three terms in the projection penalty. Log marks regularize all
inverse densities. Positive diagonal terms have finite radial integrals
by the mark moments and the Gaussian tails, and so dominate the signed
cross term. Zero density points cost zero in a marked term.

With |x-y|=1 by scaling, a_x=u,a_y=t*u. An ordered edge against
q dx dy/I, q=|P|², has score (both orientations summed) against E.
The Mellin dual coefficient is -t³ score. Numerical log integration and
interpolation, even on a dense grid, do not certify the continuum.
"""
from functools import lru_cache
from itertools import product
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.special import roots_hermitenorm


def spherical_normal(r, shift, sd):
    z = r*abs(shift)/sd**2
    avg = np.divide(-np.expm1(-2*z), 2*z, out=np.ones_like(z), where=z>0)
    return avg*np.exp(-.5*((r-abs(shift))/sd)**2)/(sd*np.sqrt(2*np.pi))**3


def kernels(r, d, w):
    short = spherical_normal(r,1,w)+spherical_normal(r,d,w)
    long = spherical_normal(r,1+d,w*np.sqrt(2))
    h = w/np.sqrt(2)
    overlap = np.exp(-((1+d)/(2*w))**2)
    sq = (spherical_normal(r,1,h)+spherical_normal(r,d,h)
          +2*overlap*spherical_normal(r,(1-d)/2,h))/(2*w*np.sqrt(np.pi))**3
    return short, long, sq


@lru_cache(maxsize=12)
def tables(v, d, w, order=56, size=5401):
    # I_n(m) = int s^n phi(s) exp(-k(log s-m)^2/(2 v^2)) dlog s
    # factor out exp(n*m). Long/short use k=2 and projection k=3.
    grid = np.linspace(-12.,4.,size)
    x,y = roots_hermitenorm(order)
    out = []
    for k,n,which in ((2,7,(0,1)),(3,10,(2,))):
        h = v/np.sqrt(k)
        r = np.exp(grid[:,None]+x*h)
        F = kernels(r,d,w)
        for j in which:
            value = F[j]@(h*y*np.exp(n*x*h))
            out.append(CubicSpline(grid,value))
    return out


def channels(t,u,shape,order=56,size=5401):
    a,b,v,d,w = shape
    ss,ll,rr = tables(v,d,w,order,size)
    def one(x,y):
        # x,y are log(a_i/u), i.e. 0 or log(t). Combine powers before
        # evaluation so no negative powers of u occur on the u=0 face.
        X,Y = x-np.log(a),y-np.log(b)
        l = np.log(np.maximum(u,1.e-300))
        def edge(X,Y,n,k,F):
            m = (X+(k-1)*Y)/k
            factor = n*m-3*(x+(k-1)*y)-.5*((X-Y)/v)**2*(k-1)/k
            return u*np.exp(factor)*np.maximum(0,F(np.clip(l+m,-12.,4.)))
        return edge(X,Y,7,2,ss), edge(x-np.log(b),Y,7,2,ll), edge(X,Y,10,3,rr)
    z = np.log(t)
    f,g = one(0.,z),one(z,0.)
    price = np.sqrt(2*np.pi)*v*np.exp(8*v*v)
    return (*(p+q for p,q in zip(f,g)), price*a**-4, price*b**-4)


def combine(c,L,delta):
    short, long, square, A, B = c
    J = max(0., (1-delta)*(1+L)-1)
    return (short-J*long-.5*delta*square)/(A+(1-delta)*B/(4*L))


def score(t,u,spec,order=56,size=5401):
    return combine(channels(t,u,tuple(spec[:5]),order,size),*spec[5:])


def search(t,u,E):
    # Only the training-grid support guides selection. The three endpoint
    # allocations span each linear-fractional delta segment for a fixed L.
    tested = 0
    choices = {'Jordan': [], 'mixed': [], 'projection': []}
    for v,d,w in ((.028,1.03,.025),(.045,1.08,.043),(.078,1.15,.073),
                  (.12,1.25,.12),(.19,1.45,.24),(.28,1.6,.42)):
        for a,ratio in product(np.geomspace(.035,2.,68), (1.,.94,.84,.71,.5,.35,1.18,1.45,2.)):
            shape = (float(a),float(a*ratio),v,d,w)
            S,D,R,A,B = channels(t,u,shape)
            c = S@E,D@E,R@E,A,B
            for L in (.32,.55,.85,1.25,2.,3.5,7.):
                for key,delta in [('Jordan',0.), ('mixed',L/(1+L)), ('projection',1.)]:
                    if key=='projection' and L!=1.25:
                        continue
                    choices[key].append((float(combine(c,L,delta)),shape+(L,delta)))
                    tested+=1
    keep = []
    report = {}
    for key,rows in choices.items():
        rows.sort(reverse=True)
        # Keep both active and inactive candidates; avoid repeated shapes.
        used = set()
        for value,spec in rows:
            if spec[:5] not in used:
                keep.append(spec)
                used.add(spec[:5])
            if len(used)==20:
                break
        report[key] = dict(peak_score=rows[0][0], spec=rows[0][1],
                           above_unit=sum(r>1 for r,_ in rows))
    return keep,dict(trials=tested, parameter_order=['a','b','v','d','w','L','delta'],
                     retained=len(keep), by_allocation=report)
