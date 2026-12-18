from local import *
from contact import lane_rho
def positive(t): return np.maximum(t,0)
def profile(f,N,r):
    return np.cbrt(N*(lane_rho(r) if f=='lane' else 252*(1-r)**6/(4*np.pi)))
def gl(n):
    z,w=roots_legendre(n)
    return .5*(1+z),.5*w
def pairs(f,N,n,h):
    s,w=gl(n)
    t,v=gl(n)
    x,y=gl(h)
    r=s[:,None]*t
    a=profile(f,N,r); b=profile(f,N,s)
    m=4*np.pi*w*s**2*b**3
    I=m@b
    # both orientations, inner integration dr=s dt and angular dd=2r dx
    weight=(m[:,None]*4*np.pi*r**2*v*a**3)/I
    d=(s[:,None]-r).ravel()[:,None]+2*r.ravel()[:,None]*x
    return a.ravel()[:,None],np.broadcast_to(b[:,None],r.shape).ravel()[:,None],d,weight.ravel()[:,None]*y,b,m/I
def cross(a,b,d,p,q):
    if p==0 and q==0: return np.zeros_like(d)
    z=(b*b*q if p==0 else a*a*p if q==0 else 1/(1/(a*a*p)+1/(b*b*q)))
    return (2*d/(a*b))*(z/np.pi)**1.5*np.exp(-z*d*d)
