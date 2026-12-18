"""Mixed Fourier profile SDP. One free PSD block plus nonnegative hats and
optional complex-character rays. Nesterov-Todd predictor-corrector in svec coordinates.
All pair rows have been divided by max(theta^2,0.001)."""
from pathlib import Path
import time,sys,resource,json
import numpy as np
from scipy.linalg import cho_factor,cho_solve
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from blas_limits import local_serial
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'m1_beyond/multiscale_obstruction'))
from hybrid_dual import Hybrid
sys.path.insert(0,str(here.parent/'m1_cert_10938'))
from build_cert_10938 import hats
local_serial()
t0=time.monotonic()
def show(*args):print('%.2f'%(time.monotonic()-t0),*args,flush=True)
def sym(x):return (x+x.T)/2
class Svec:
    def __init__(self,d):
        self.d=d;self.i,self.j=np.triu_indices(d)
        self.f=np.sqrt(1.+(self.i!=self.j));self.n=len(self.f)
    def pack(self,x):return x[...,self.i,self.j]*self.f
    def mat(self,x):
        z=np.zeros((self.d,self.d));z[self.i,self.j]=z[self.j,self.i]=x/self.f;return z
    def kron(self,W):
        i=self.i;j=self.j;a=i[:,None];b=j[:,None]
        return (W[a,i]*W[b,j]+W[a,j]*W[b,i])*self.f[:,None]*self.f/2
def solve(A,b,c,sv,steps=160):
    # A x+s=b, s>=0, X=mat(x[-q:]) >=0. c+A^T y=(0,Z), y,Z>=0.
    m,n=A.shape;q=sv.n;d=sv.d
    x=np.r_[np.zeros(n-q),sv.pack(.01*np.eye(d))]
    s=np.maximum(.05,b-A@x); y=np.full(m,1./m);Z=np.eye(d)
    y[-(n-q):]=np.maximum(c[:n-q],.001)
    best=None;besterr=1e100
    for it in range(steps):
        X=sv.mat(x[-q:])
        rp=b-A@x-s;rd=c+A.T@y;rd[-q:]-=sv.pack(Z)
        gap=s@y+np.sum(X*Z);mu=gap/(m+d)
        err=gap+np.max(abs(rp))+np.max(abs(rd))+abs(c@x+b@y)
        if err<besterr:
            besterr=err;best=x.copy(),y.copy(),err,gap
        if it%20==0 or err<2e-8:show('nt',it,'C',c@x,'price',-b@y,'gap',gap,'err',err)
        if err<1e-7 or (it>14 and err>besterr*250):break
        try:L=np.linalg.cholesky(X)
        except np.linalg.LinAlgError:break
        ev,U=np.linalg.eigh(sym(L.T@Z@L))
        D=np.sqrt(np.maximum(1e-32,ev));Dsq=np.sqrt(D)
        R=(L@U)/Dsq
        V=np.linalg.inv(R)
        W=V.T@V
        scale=y/s;M=A*np.sqrt(scale)[:,None]
        B=M.T@M;B[-q:,-q:]+=sv.kron(W)
        diag=1/np.sqrt(B.diagonal())
        H=diag[:,None]*B*diag
        try:fac=cho_factor(H,lower=True,check_finite=False)
        except np.linalg.LinAlgError:fac=cho_factor(H+1e-12*np.eye(n),lower=True,check_finite=False)
        def direction(tau=0.,aff=None):
            dc=np.diag(tau/D)
            f=(tau-y*rp)/s
            if aff is not None:
                dx,ds,dy,dZ,aa,bb=aff
                dc-=(aa@bb+bb@aa)/(D[:,None]+D)
                f-=ds*dy/s
            rhs=-c-A.T@f
            rhs[-q:]+=sv.pack(V.T@dc@V)
            dx=diag*cho_solve(fac,diag*rhs,check_finite=False)
            ds=rp-A@dx
            dy=f-y+scale*(rp-ds)
            aa=sym(V@sv.mat(dx[-q:])@V.T)
            bb=dc-np.diag(D)-aa
            dZ=sym(V.T@bb@V)
            return dx,ds,dy,dZ,aa,bb
        def st(a,f,z,r):
            ev=np.linalg.eigvalsh(z/Dsq[:,None]/Dsq)[0]
            return min(1.,r/max(1.e-30,-ev,-np.min(f/a)))
        aff=direction()
        dx,ds,dy,dZ,aa,bb=aff
        ap=st(s,ds,aa,1.);ad=st(y,dy,bb,1.)
        ga=(s+ap*ds)@(y+ad*dy)+np.sum((X+ap*sv.mat(dx[-q:]))*(Z+ad*dZ))
        sigma=np.clip(ga/gap,0.,.95)**3
        dx,ds,dy,dZ,aa,bb=direction(mu*max(sigma,1e-4),aff)
        ap=st(s,ds,aa,.985);ad=st(y,dy,bb,.985)
        s+=ap*ds;x+=ap*dx;y+=ad*dy;Z+=ad*dZ
    if best is None:raise ArithmeticError('no solution')
    return best
def kernel(t,u,k,model,sv):
    raw=model.features(t,u).reshape(len(u),sv.d,sv.d)
    out=sv.pack((raw+raw.transpose(0,2,1))/2)
    return np.column_stack([-t**3*(1+t)*u,-hats(u,k)[:,:-1]-t**6*hats(t*u,k)[:,:-1],out])
def hat_cost(k):
    a,b=k[:-1],k[1:];cost=np.zeros(len(k))
    cost[:-1]+=4*np.pi*(b-a)*(2*a+b)/6;cost[1:]+=4*np.pi*(b-a)*(a+2*b)/6
    return cost[:-1]
def grid(level):
    k=np.unique(np.r_[0,np.geomspace(.0003,.05,10*level),np.linspace(.05,.35,13*level+1),
                      np.linspace(.35,1.5,24*level+1),np.geomspace(1.5,6.,7*level),10.,20.,50.])
    tt=np.unique(np.r_[np.geomspace(.00005,.2,14*level),np.linspace(.2,1,42*level+1)])
    uu=np.unique(np.r_[k,(k[1:]+k[:-1])/2])
    return k,tt,uu
def run(level,tag):
    model=Hybrid();sv=Svec(model.W.shape[1])
    k,tt,uu=grid(level);t=np.repeat(tt,len(uu));u=np.tile(uu,len(tt))
    scale=np.maximum(t*t,.003)
    A=np.vstack([kernel(p,uu,k,model,sv) for p in tt])/scale[:,None]
    b=-t**3/scale
    c=np.r_[1.,hat_cost(k),1.,np.zeros(sv.n-1)]
    cscale=1/np.maximum(np.max(abs(A),axis=0),np.maximum(c*1.,1.e-6))
    # Congruence is unnecessary on the whitened PSD block.
    cscale[len(k):]=1.
    A*=cscale;c*=cscale
    lin=-np.eye(len(k),len(c))
    show('grid',len(tt),len(uu),len(k),A.shape)
    # Include sparse interior rows plus the entire theta=1 and near-origin faces.
    ids=np.unique(np.r_[np.arange(0,len(t),max(5,6*level**2)+1), np.flatnonzero((t==1)|((u==0)&(t>.15)))])
    for rnd in range(16):
        mat=np.vstack([A[ids],lin]);rhs=np.r_[b[ids],np.zeros(len(k))]
        x,y,err,gap=solve(mat,rhs,c,sv)
        res=A@x-b
        price=np.zeros(len(t));price[ids]=y[:len(ids)]/scale[ids]
        show('round',rnd,len(ids),'objective',c@x,'err',err,'worst',max(res),'viol',sum(res>1e-7))
        np.savez(tag+'.npz',tt=tt,uu=uu,k=k,price=price,x=x*cscale,objective=c@x,err=err,gap=gap,
                 theta=t[ids],u=u[ids],W=model.W,worst=max(res),round=rnd)
        if err>0.1 or max(res)<1.5e-7:break
        worst=res.reshape(len(tt),-1).argmax(axis=0)*len(uu)+np.arange(len(uu))
        bad=np.flatnonzero(res>8e-8)
        add=bad[np.argsort(res[bad])[-230:]]
        keep=ids[(price[ids]>1.e-6)|(res[ids]>-1.e-6)]
        ids=np.unique(np.r_[np.flatnonzero((t==1)|(u==0)),keep,worst[res[worst]>1.e-7],add,ids[np.argsort(res[ids])[-200:]]])
    show('rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2])
