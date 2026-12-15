from opt import *
from scipy.special import comb
def bern(x,n):
    return np.stack([comb(n,i)*x**i*(1-x)**(n-i) for i in range(n+1)],axis=-1)
def design(f,N,n,h,ps,deg,pri,cut):
    a,b,d,w,z,m=pairs(f,N,n,h)
    keep=w.sum(1)>cut
    a,b,d,w=[x[keep] for x in (a,b,d,w)]
    a0=profile(f,N,np.zeros(1))[0]
    P=bern(a/a0,deg); R=bern(b/a0,deg)
    ix=np.repeat(np.arange(len(ps)),deg+1)
    jx=np.tile(np.arange(deg+1),len(ps))
    u,v=np.triu_indices(len(ix))
    C=(((a[:,:,None]*bern(a/a0,pri)+b[:,:,None]*bern(b/a0,pri))*d[:,:,None]).reshape(-1,pri+1))
    budget=(m*z)@bern(z/a0,pri)
    # Normalize with the unit-scale L2 Gram
    g=1/(1/ps[:,None]+1/ps)
    G=(g/np.pi)**1.5
    lam,V=np.linalg.eigh(G)
    W=V/np.sqrt(np.maximum(lam,lam[-1]*1.e-10))
    A=np.kron(W,np.eye(deg+1))
    T=np.empty((w.size,len(u)))
    H=np.stack([cross(a,b,d,p,q) for p in ps for q in ps],axis=-1).reshape(w.size,-1)
    H=(H@np.kron(W,W)).reshape(d.shape+(len(ps),len(ps)))
    for l,(i,j) in enumerate(zip(u,v)):
        Z=H[:,:,ix[i],ix[j]]*P[:,:,jx[i]]*R[:,:,jx[j]]
        if i!=j: Z+=H[:,:,ix[j],ix[i]]*P[:,:,jx[j]]*R[:,:,jx[i]]
        T[:,l]=Z.ravel()
    return a0,u,v,T,C,budget,w.ravel(),A
def fit(f,N,n,h,ps,deg=1,pri=2,method='lbfgs',cut=1.e-10,verbose=True,rank=4,it=500):
    a0,u,v,T,C,budget,w,A=design(f,N,n,h,ps,deg,pri,cut)
    k=len(A)
    if method=='sdp':
        import cvxpy as cp
        Q=cp.Variable((k,k),symmetric=True)
        z=cp.Variable(pri+1,nonneg=True)
        # Linear change of scale for the individual epigraph constraints.
        s=np.sqrt(w/w.max()).clip(.005,1)
        obj=budget@z+(w/s)@cp.pos(s+cp.multiply(s[:,None],T)@Q[u,v]-cp.multiply(s[:,None],C)@z)
        prob=cp.Problem(cp.Minimize(obj),[Q>>0])
        prob.solve(solver='CLARABEL',max_threads=2,tol_gap_abs=1.e-6,tol_gap_rel=1.e-6,tol_feas=1.e-6)
        e,U=np.linalg.eigh(Q.value)
        B=A@(U[:,e>0]*np.sqrt(e[e>0]))
        info=dict(status=prob.status,raw=prob.value,eig=e.tolist())
        co=np.maximum(0,z.value)
    else:
        def cost(x):
            B=x[pri+1:].reshape(k,rank)
            Q=B@B.T
            R=1+T@Q[u,v]-C@x[:pri+1]
            t=w*(R>0)
            val=budget@x[:pri+1]+t@R
            grad=np.zeros_like(Q)
            grad[u,v]=T.T@t
            return val,np.r_[budget-C.T@t,((grad+grad.T)@B).ravel()]
        rng=np.random.default_rng(319)
        b0=.29*rng.standard_normal((k,rank))
        sol=minimize(cost,np.r_[np.full(pri+1,.72),b0.ravel()],jac=True,bounds=[(0,None)]*(pri+1)+[(None,None)]*b0.size,
                     method='L-BFGS-B',options=dict(maxiter=it,maxls=55,ftol=1.e-12,gtol=1.e-9,maxcor=24))
        B=A@sol.x[pri+1:].reshape(k,rank)
        co=sol.x[:pri+1]
        info=dict(status=sol.message,raw=sol.fun,nit=int(sol.nit))
    if verbose: print(f,N,n,h,method,info,co,flush=True)
    return dict(case=f,N=N,n=n,h=h,ps=ps.tolist(),deg=deg,B=B.tolist(),z=co.tolist(),a0=a0,**info)
def evaluate_smooth(rec,n,h):
    f,N=rec['case'],rec['N']
    ps=np.array(rec['ps']); B=np.array(rec['B']); co=np.array(rec['z'])
    a,b,d,w,z,m=pairs(f,N,n,h)
    a0=rec['a0']; deg=rec['deg']
    mu=lambda x: x*(bern(np.minimum(x/a0,1.),len(co)-1)@co)
    val=m@mu(z)
    Q=(B@B.T).reshape(len(ps),deg+1,len(ps),deg+1)
    for l in range(0,len(d),320):
        sl=slice(l,l+320)
        x,y,D=a[sl],b[sl],d[sl]
        R=1-(mu(x)+mu(y))*D
        P=bern(x.ravel()/a0,deg); S=bern(y.ravel()/a0,deg)
        G=np.einsum('abcd,ib,id->iac',Q,P,S)
        for i,p in enumerate(ps):
            for j,q in enumerate(ps):
                R+=G[:,i,j,None]*cross(x,y,D,p,q)
        val+=np.sum(w[sl]*np.maximum(R,0))
    return val
if __name__=='__main__':
    for k,deg in [(7,1),(10,1),(10,0)]:
        ps=np.geomspace(.9,390.,k)
        for f,N in CASES:
            rec=fit(f,N,18,24,ps,deg,it=380)
            print('replay',evaluate_smooth(rec,49,60),flush=True)
