"""Exploratory multi-exponent search. Floating pencil values can be spurious for nearly dependent bases. Only run.py certifies a fixed vector."""
from search import *
from scipy.optimize import minimize
from verify import beta,target
def kernels(ms):
    def components(m):
        p={m:Q(1)}
        v=mul({(2,0,0):1,(0,2,0):-1,(1,0,1):-8},p)
        j=mul(D,p)
        t0=add(image(p,Q(0)),scale(v,-1))
        t1=add(image(p,Q(1)),scale(image(p,Q(0)),-1),j)
        return t0,t1,v,j
    polys=[components(m) for m in ms]
    G=np.empty((len(ms),len(ms),4,4))
    for i,p in enumerate(polys):
        for k,q in enumerate(polys[:i+1]):
            for j,u in enumerate(p):
                for l,v in enumerate(q):
                    G[k,i,l,j]=G[i,k,j,l]=float(combine(square_terms(mul(u,v),Q(1,2))))
    return G,np.array(list(map(sum,ms)))

def matrix(ker,idx,a,der=False):
    G,d=ker
    A=a[:,None]; B=a[None,:]
    w=1/(A+B)
    dd=d[idx]
    m=dd[:,None]+dd[None,:]+2
    scale=w**m
    z=(float(-target-beta))/2
    c=float((target-beta)**2)/4
    ones=np.ones_like(w)
    u=np.stack([ones,A*w,w,(z-A*A)*w*w],axis=2)
    F=G[np.ix_(idx,idx)]
    J=F[:,:,3,3]*w**4
    fv=np.einsum('ijkl,jil->ijk',F,u)
    R=np.einsum('ijk,ijk->ij',fv,u)-c*J
    if not der: return R*scale,J*scale
    du=np.stack([0*ones,B*w*w,-w*w,-2*A*w*w-2*(z-A*A)*w**3],axis=2)
    dv=np.stack([0*ones,-B*w*w,-w*w,-2*(z-B*B)*w**3],axis=2)
    dr=np.einsum('ijk,ijk->ij',fv,du)+np.einsum('jik,ijk->ij',fv,dv)+4*w*c*J
    return R*scale,J*scale,(dr-m*w*R)*scale,-(m+4)*w*J*scale

def opt(ker,idx,a,limit=300):
    def val(x):
        a=np.exp(x)
        r,s,dr,ds=matrix(ker,idx,a,True)
        scale=1/np.sqrt(np.diag(s))
        f=scale[:,None]*scale[None,:]
        try:
            ev,vec=eigh(r*f,s*f,subset_by_index=[0,0])
        except np.linalg.LinAlgError:
            return 1e4,np.zeros_like(x)
        v=vec[:,0]*scale
        return ev[0]*1e5,2*v*((dr-ev[0]*ds)@v)*a*1e5
    ans=minimize(val,np.log(a),jac=True,method='L-BFGS-B',bounds=[(-0.5,3)]*len(a),
                 options=dict(maxiter=limit,ftol=1e-11))
    return np.exp(ans.x),ans.fun*1e-5

def select(ker,idx,a,n=22,initial=None):
    r,s=matrix(ker,idx,a)
    orig=r
    h=s[0,:]/s[0,0]
    r=r-np.outer(h,r[0,:])-np.outer(r[:,0],h)+r[0,0]*np.outer(h,h)
    r[0,:]=orig[0,:]-orig[0,0]*h; r[:,0]=r[0,:]; r[0,0]=orig[0,0]
    r[np.diag_indices_from(r)]=np.maximum(np.diag(r),1e-28)
    sc=1/np.sqrt(np.diag(r))
    R=r*sc[:,None]*sc[None,:]
    R=(R+R.T)*.5
    L=[0] if initial is None else initial
    for it in range(100):
        g=np.linalg.inv(R[np.ix_(L[1:],L[1:])])
        c=-g@R[L[1:],0]
        M=[k for k in range(1,len(idx)) if k not in L]
        u=R[np.ix_(M,L[1:])]@g
        d=1-np.sum(u*R[np.ix_(M,L[1:])],axis=1)
        w=R[M,0]-u@R[L[1:],0]
        ok=(d>1e-9) & ((idx[M]!=idx[0]) | (abs(a[M]-a[0])>1e-5))
        d[~ok]=1
        w[~ok]=0
        if len(L)<n:
            L.append(M[np.argmax(w**2/d)])
            continue
        cost=(c[None,:]+u*(w/d)[:,None])**2/(np.diag(g)[None,:]+u**2/d[:,None])-(w**2/d)[:,None]
        if cost.min()>-1e-14: break
        i,j=np.unravel_index(cost.argmin(),cost.shape)
        L[j+1]=M[i]
    return L
def trial(ker,ms,ii,aa,n=22):
    grid=np.array([1.3,1.55,1.8,2.,2.35,2.8,3.4,4.,5.5,8.,12.])
    xx=np.repeat(np.arange(len(ms)),len(grid))
    yy=np.tile(grid,len(ms))
    for step in range(6):
        ids=np.r_[ii,xx];exps=np.r_[aa,yy]
        L=select(ker,ids,exps,n,list(range(len(ii))))
        ii=ids[L]
        aa,err=opt(ker,ii,exps[L])
        print(step,err)
        if err<0: print([(ms[i],round(float(x),6)) for i,x in zip(ii,aa)])
        if err<0: break
    return ii,aa
if __name__=='__main__':
    ms=modes(5)
    ker=kernels(ms)
    for a in [2.,1.8,2.2,1.92,1.7,2.1]:
        trial(ker,ms,np.array([0]),np.array([a]))
