"""Floating proposal only. Final witnesses are checked separately in verify.py."""
import numpy as np
from scipy.linalg import eigh
from verify import image,mul,integrate,add,scale,square_terms,combine,Q,verify,D
def modes(n,lower=0,extra=0):
    return [(d-j-k,j,k) for d in range(n+1) for j in range(0,min(d+extra,8)+1,2)
            for k in range(d+extra-j+1) if d-j-k>=lower and (d>=2 or d-j-k>=0)]
def matrices(ms):
    a=Q(1)
    ps=[{m:Q(1)} for m in ms]
    js=[mul(D,p) for p in ps]
    vs=[mul({(2,0,0):1,(0,2,0):-1,(1,0,1):-8},p) for p in ps]
    ts=[add(image(p,a),scale(v,-1)) for p,v in zip(ps,vs)]
    def gram(left,right,inv=False):
        m=np.empty((len(ms),len(ms)))
        for i,p in enumerate(left):
            for j,q in enumerate(right):
                if j>i and left is right: break
                z=mul(p,q)
                m[i,j]=float(combine(square_terms(z,a)) if inv else integrate(z,a))
                if left is right: m[j,i]=m[i,j]
        return m
    s,t,v=gram(ps,js),gram(ps,ts),gram(ps,vs)
    tt,tv,vv=gram(ts,ts,True),gram(ts,vs,True),gram(vs,vs,True)
    return s,t,v,tt,tv+tv.T,vv
def mat(mm,a):
    s,t,v,tt,tv,vv=mm
    h=a*a*t+a*v
    e=2.90372438
    r=a**4*tt+a**3*tv+a*a*vv+2*e*h+e*e*s
    return r,s,h
def prop(ms,mm,a,idx=None,digits=11):
    if idx is None: idx=list(range(len(ms)))
    z=np.ix_(idx,idx)
    r,s,h=mat(mm,float(a))
    w,c=eigh(r[z],s[z],subset_by_index=[0,0])
    c=c[:,0]
    p={ms[l]:round(x/c[0]*float(a)**sum(ms[l])*10**digits) for l,x in zip(idx,c)}
    res=verify(p,Q(a))
    print(len(idx),a,w[0],float(res['energy']),float(res['variance_interval'][1]),float(res['temple_lower']),flush=True)
    return p
if __name__=='__main__':
    ms=modes(6)
    mm=matrices(ms)
    for n in (3,4,5,6):
        for i in (14,16,18,19,20,21,22,24,26):
            prop(ms,mm,Q(i,10),list(range(len(modes(n)))))

def sparse(ms,mm,a,n=22):
    r,s,h=mat(mm,float(a))
    # The Temple inequality at target is equivalent to (H-target)(H-beta) <= 0
    # on the trial vector. Minimize its expectation at fixed constant term.
    e=2.90372438
    b=2.1875
    t=2.9037474
    A=r+(t+b-2*e)*h+(t*b-e*e)*s
    sc=1/np.sqrt(np.diag(A)[1:])
    sc=np.r_[1,sc]
    A=A*sc[:,None]*sc[None,:]
    A=(A+A.T)/2
    L=list(range(1,len(ms)))
    def solve(L):
        g=np.linalg.inv(A[np.ix_(L,L)])
        c=-g@A[L,0]
        return A[0,0]+c@A[L,0],g,c
    while len(L)+1>n:
        val,g,c=solve(L)
        L.pop(np.argmin(c*c/np.diag(g)))
    for _ in range(60):
        val,g,c=solve(L)
        M=[k for k in range(1,len(ms)) if k not in L]
        u=A[np.ix_(M,L)]@g
        d=np.diag(A)[M]-np.sum(u*A[np.ix_(M,L)],axis=1)
        v=A[M,0]+u@(-A[L,0])
        cost=(c[None,:]+u*(v/d)[:,None])**2/(np.diag(g)[None,:]+u**2/d[:,None])-(v**2/d)[:,None]
        if cost.min()>-1e-16: break
        i,j=np.unravel_index(cost.argmin(),cost.shape)
        L[j]=M[i]
    return prop(ms,mm,a,[0]+sorted(L))

def extended(n,neg,kin):
    return [(d-q,j,q-j) for d in range(n+1) for q in range(d+1+(neg if d>=2 else 0))
            for j in range(0,q+1+(min(kin,q-1) if q>=2 and d>=2 else 0),2)]
