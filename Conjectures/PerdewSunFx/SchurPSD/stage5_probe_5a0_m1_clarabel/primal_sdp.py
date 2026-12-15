"""Positive shell mixtures, no factorization constraint. Exact finite Schur
completion by the bound sum_l |m^T K_l m| <= 1 on all logarithmic bands."""
import sys,time,json
from pathlib import Path
import scipy.sparse as sp
import numpy as np
import clarabel as cb
sys.path.insert(0,'../stage4_probe_m1_infimum')
from primal_symmetric import Model, params, Op
from blas_limits import local_serial
local_serial()
def bands(op,nv):
    n=op.n
    k,g=op.k,op.g
    m=(np.log(k[1]/k[0])/(2*np.pi**2))**.5*k**1.5/g
    H=np.zeros((n*(n+1)//2,nv))
    C=np.zeros((len(op.parts),nv))
    for l,I,B in op.parts:
        j=np.arange(l,n); i=j-l
        H[np.ix_(j*(j+1)//2+i,I)]=B*(2 if l else 1)**.5
        C[l,I]=(1+(l>0))*(m[i]*m[j])@B
    return H,C
def fit(name,h,nb,spacing,width,div,lo,hi):
    start=time.monotonic()
    d=Model(h,*params(h,nb,spacing,width))
    r=np.unique(np.r_[0,np.arange(.001,.125,.002),np.arange(.125,.38,.004),np.arange(.38,1.7,.006),np.arange(1.7,3.2,.025)])
    M=d.M(r,12)
    k=np.r_[np.arange(0,105,.16),np.geomspace(105,1700,280)]
    om=np.linspace(0,np.pi/h,521)
    diag=np.zeros((len(k),d.n))
    diag[:,d.groups[0]]=d.diagonal(k)*(1+(k/7)**2)[:,None]
    L=np.vstack([d.A,M,-d.symbol(om),-diag])
    b=np.r_[np.ones(1+len(r)),np.zeros(len(k)+len(om))]
    cond=1/np.maximum(M.max(0),1.)
    op=Op(d,div,cond,phase=.237,lo=lo,hi=hi)
    H,C=bands(op,d.n);p=len(C);N=d.n+p
    G=sp.vstack([-sp.eye(N),sp.hstack([sp.csc_matrix(L*cond),sp.csc_matrix((len(b),p))]),
        sp.hstack([sp.csc_matrix(C),-sp.eye(p)]),sp.hstack([sp.csc_matrix(-C),-sp.eye(p)]),
        sp.csc_matrix(np.r_[np.zeros(d.n),np.ones(p)][None,:])],format='csc')
    rhs=np.r_[np.zeros(N),b,np.zeros(2*p),1.]
    A=sp.vstack([G,sp.hstack([-sp.csc_matrix(H),sp.csc_matrix((len(H),p))])],format='csc')
    Q=sp.csc_matrix((N,N));cost=np.r_[-d.E*cond,np.zeros(p)]
    conf=cb.DefaultSettings();conf.max_threads=2;conf.max_iter=90;conf.time_limit=285.
    conf.tol_gap_abs=conf.tol_gap_rel=conf.tol_feas=1e-9
    conf.direct_solve_method='faer'
    print('model',d.n,op.n,A.shape,A.nnz,time.monotonic()-start,flush=True)
    solver=cb.DefaultSolver(Q,cost,A,np.r_[rhs,np.zeros(len(H))],[cb.NonnegativeConeT(len(rhs)),cb.PSDTriangleConeT(op.n)],conf)
    sol=solver.solve();y=np.asarray(sol.x)[:d.n];x=cond*y
    info=dict(status=str(sol.status),seconds=time.monotonic()-start,n=d.n,energy=d.E@x,A=d.A@x,M=max(M@x),minweight=min(x),symbol=min(d.symbol(om)@x),diag_scaled=min(diag@x),K_scaled=np.linalg.eigvalsh(op.mat(y))[0],contact_mass_bound=sum(abs(C@y)),grid=dict(r=len(r),diagonal=len(k),omega_symbol=len(om),coupled_k=len(op.k),min_k=min(op.k),max_k=max(op.k),phase=.237,h=h,div=div),gap=sol.obj_val_dual-sol.obj_val)
    print(info,flush=True)
    Path(name+'.json').write_text(json.dumps(info,allow_nan=False,indent=2))
    np.savez(name+'.npz',h=h,J=d.J,R=d.R,D=d.D,x=x,ktrain=op.k)
if __name__=='__main__':
    name,h,nb,spacing,width,div,lo,hi=sys.argv[1:]
    fit(name,float(h),int(nb),float(spacing),float(width),int(div),float(lo),float(hi))
