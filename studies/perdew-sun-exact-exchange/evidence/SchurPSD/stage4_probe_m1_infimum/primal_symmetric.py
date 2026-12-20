"""Positive radial shells in z=sqrt(theta)u, log-label splines.
Variables are Lambda masses theta^(7/2) dmu. For j>=1 theta=exp(-s),
s has reflected cubic spline density centered at (j-1) h. j=0 is an atom.
K(x,y) has kernel rho(|x-y|) * fhat(exp((x+y)/2)), plus a diagonal.
Nyström training is finite only. S = 2*(atom+sinc^4*cosine series).
"""
import numpy as np, time, sys, json, resource
from pathlib import Path
from scipy.linalg import cho_factor, cho_solve
from scipy.special import erf,roots_legendre
from scipy.sparse import csr_matrix
from scipy.optimize import minimize_scalar
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'m1_beyond/non_gram_obstruction'))
from primal import shell_ft,shell_value
def spline(t):
    t=np.abs(t)
    return np.where(t<=1,2/3-t*t*(1-t/2),np.maximum(2-t,0)**3/6)
def params(h,nb,spacing,width,more=False):
    radii=np.expm1(np.arange(0,np.log(1+1.75/.065),spacing))*.065
    sig=width*(radii+.065)
    # Exclude only very distant columns on the first solve.
    i,j=np.indices((nb+1,len(radii)))
    ok=((i<=2)|((radii>=np.minimum(.31,.067*(i-2)*h))&(radii<=1.65*np.exp(-.32*(i-2)*h))))
    ids=i[ok]
    R=radii[j[ok]]
    sd=sig[j[ok]]
    return np.r_[ids,0],np.r_[R,-1],np.r_[sd,7.]
class Model:
    def __init__(self,h,J,R,D):
        self.h=h;self.J=J;self.R=R;self.D=D;self.n=len(J);self.nb=max(J)
        self.groups=[np.where(J==j)[0] for j in range(self.nb+1)]
        self.inds=np.arange(self.nb)
        self.E=np.r_[np.divide(erf(R[:-1]/(np.sqrt(2)*D[:-1])),R[:-1],out=np.sqrt(2/np.pi)/D[:-1],where=R[:-1]!=0),D[-1]/2]
        self.A=np.where(J==0,2,2*np.cosh((J-1)*h/2)*(np.sinh(h/4)/(h/4))**4)
    def rho(self,z):
        return spline(z-self.inds)+spline(z+self.inds)
    def M(self,r,order=10):
        q,w=roots_legendre(order);n=self.nb;h=self.h
        nodes=(np.arange(n+1)[:,None]+(1+q)/2).ravel()
        W=self.rho(nodes[:,None])*np.tile(w/2,n+1)[:,None]
        # M = e^(2s) f(e^(-s/2) r) + e^(-2s) f(e^(s/2) r)
        mat=np.empty((len(r),self.n))
        i=self.groups[0][:-1]
        mat[:,i]=2*shell_value(r,self.R[i],self.D[i])
        a=self.D[-1];mat[:,-1]=a**3/(4*np.pi)*np.exp(-a*r)
        for k,ii in enumerate(self.groups[1:]):
            ids=W[:,k]>0
            v=W[ids,k];s=h*nodes[ids]
            res=np.zeros((len(r),len(ii)))
            for t,b in zip(np.exp(s/2),v):
                res+=b*(t**4*shell_value(r/t,self.R[ii],self.D[ii])+shell_value(r*t,self.R[ii],self.D[ii])/t**4)
            mat[:,ii]=res
        return mat
    def symbol(self,omega):
        p=omega[:,None]*self.h
        return 2*np.where(self.J==0,1,np.cos(p*(self.J-1))*np.sinc(p/(2*np.pi))**4)
    def diagonal(self,k):
        ii=self.groups[0][:-1]
        a=self.D[-1]
        return 2*np.column_stack([shell_ft(k,self.R[ii],self.D[ii]),(1+(k/a)**2)**-2])
class Op:
    def __init__(self,d,div,cond,phase=.0,lo=.04,hi=850.):
        step=d.h/div
        k=np.exp(step*(phase+np.arange(np.floor(np.log(lo)/step),np.ceil(np.log(hi)/step)+1)))
        self.k=k; n=self.n=len(k)
        self.parts=[]; self.g=g=(1+(k/6)**2)**.72
        for l in range((d.nb+1)*div):
            v=d.rho(l/div)/div
            ids=np.flatnonzero(v>0)+1
            I=np.concatenate([d.groups[i] for i in ids])
            val=shell_ft(np.sqrt(k[l:]*k[:n-l]),d.R[I],d.D[I])*v[d.J[I]-1]
            if not l:
                I=np.r_[d.groups[0],I]
                val=np.column_stack([d.diagonal(k),val])
            B=(g[l:]*g[:n-l])[:,None]*val*cond[I]
            self.parts.append((l,I,np.ascontiguousarray(B)))
    def mat(self,x):
        n=self.n
        Z=np.zeros((n,n))
        for l,I,B in self.parts:
            i=np.arange(n-l)
            Z[i,i+l]=Z[i+l,i]=B@x[I]
        return Z
    def barrier(self,x,gradient,H):
        n=self.n
        ch=cho_factor(self.mat(x),lower=True,check_finite=False)
        val=-2*np.log(np.diag(ch[0])).sum()
        if gradient is None:return val
        Z=cho_solve(ch,np.eye(n),check_finite=False)
        # Product of triangular bands can be accumulated against all columns at once.
        for j,(l,I,B) in enumerate(self.parts):
            gradient[I]-=(1+(l!=0))*(Z.diagonal(l)@B)
            for s,J,C in self.parts[:j+1]:
                i=n-l;m=n-s
                G=Z[:i,:m]*Z[l:,s:]
                if s:G+=Z[:i,s:]*Z[l:,:m]
                if l:G*=2
                pair=B.T@(G@C)
                H[np.ix_(I,J)]+=pair
                if s!=l:H[np.ix_(J,I)]+=pair.T
        return val
def fit(name,h,nb,spacing,width,div,seed='',polish=False):
    from blas_limits import local_serial
    local_serial()
    t=time.monotonic()
    j,R,D=params(h,nb,spacing,width)
    d=Model(h,j,R,D)
    r=np.unique(np.r_[0,np.arange(.001,.105,.0015),np.arange(.105,.38,.003),np.arange(.38,1.6,.006),np.arange(1.6,3.2,.025)])
    M=d.M(r,10)
    om=np.linspace(0,np.pi/h,301)
    k=np.r_[np.arange(0,78,.2),np.geomspace(78,900,225)]
    dg=np.zeros((len(k),len(j)))
    dg[:,d.groups[0]]=d.diagonal(k)*(1+(k/7)**2)[:,None]
    L=np.vstack([d.A,M,-d.symbol(om),-dg])
    b=np.r_[np.ones(len(r)+1),np.zeros(len(k)+len(om))]
    cond=1/np.maximum(1,M.max(axis=0))
    L*=cond
    op=Op(d,div,cond)
    cost=-d.E*cond
    x=np.full(d.n,1e-6);x[-1]=.07
    def value(x,deriv=False):
        sl=b-L@x
        if np.min(x)<=0 or np.min(sl)<=0:raise ValueError()
        v=-np.log(sl).sum()-np.log(x).sum()
        G=H=None
        if deriv:
            U=L/sl[:,None];G=U.sum(axis=0)-1/x;H=U.T@U+np.diag(1/x**2)
        v+=op.barrier(x,G,H)
        return v,G,H
    print('model',name,d.n,op.n,len(r),time.monotonic()-t,flush=True)
    tau0=.001 if polish else .0003
    if seed:
        z=np.load(seed+'.npz')
        old=z['x']/cond
        for f in [1e-5,.0001,.001,.005,.03,.1,.2,.5,.8]:
            y=old*(1-f)+x*f
            try:value(y)
            except (ValueError,np.linalg.LinAlgError):continue
            x=y;tau0=5e-6;break
    for tau in np.geomspace(tau0,5e-10,(11 if polish else 10) if not seed else 8):
        for it in range(85 if polish else 40):
            v,g,H=value(x,True);g+=cost/tau
            q=1/np.sqrt(H.diagonal())
            m=q[:,None]*H*q
            try:fact=cho_factor(m,lower=True,check_finite=False)
            except np.linalg.LinAlgError:fact=cho_factor(m+2e-11*np.eye(len(x)),lower=True,check_finite=False)
            dx=-q*cho_solve(fact,q*g,check_finite=False)
            slope=g@dx
            if -slope<(.025 if polish else (.1 if tau<2e-8 else 3.)):break
            a=min(1.,min(-.85*x[dx<0]/dx[dx<0],default=1.))
            sl=b-L@x;dr=L@dx; a=min(a,min(.85*sl[dr>0]/dr[dr>0],default=1.))
            U=np.linalg.inv(np.linalg.cholesky(op.mat(x)))
            ev=np.linalg.eigvalsh(U@op.mat(dx)@U.T)[0]
            if ev<0: a=min(a,-.85/ev)
            if it%20==0:print(it, -slope, a, -cost@x, ev, flush=True)
            for bt in range(55):
                y=x+a*dx
                try:
                    if value(y)[0]-v+a*(cost@dx)/tau<=.01*a*slope:
                        x=y;break
                except (ValueError,np.linalg.LinAlgError):pass
                a*=.5
            else:break
        w=cond*x
        print(round(time.monotonic()-t,2),'tau',tau,'it',it,'E',d.E@w,'A',d.A@w,'M',max(M@w),'stabilizer',w[-1],flush=True)
        np.savez(name+'.npz',x=w,h=h,J=j,R=R,D=D,E=d.E@w,A=d.A@w,tau=tau,div=div)
    print('rss_kib',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':
    name,h,n,s,w,div,*extra=sys.argv[1:]
    fit(name,float(h),int(n),float(s),float(w),int(div),*[q for q in extra if q!='--polish'],polish='--polish' in extra)
