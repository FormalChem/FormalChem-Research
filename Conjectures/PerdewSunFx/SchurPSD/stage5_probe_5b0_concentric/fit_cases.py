from angular import *
import cvxpy as cp
def features(ang,gs,n,h,with_windows):
    f,N,L,J,pri=(ang[k] for k in ('case','N','L','J','pri'))
    d,w,P,M,C,bd,U,price,ds=angle_grid(f,N,n,h,L,J,pri,with_windows)
    H=np.array(ang['H'])
    X=(H@H.transpose(0,2,1)).reshape(L+1,-1)
    angular=np.einsum('ikl,il->ik',P,M@X.T)
    # Two radial functions in the dipole channel have a free PSD coefficient matrix.
    dip=(P[:,:,1,None]*M[:,None,[0,1,J,J+1]]).reshape(d.size,4)
    del P,M
    ps=np.array(gs['ps']); B=np.array(gs['B'])
    a,b,_,_,_,_=pairs(f,N,n,h)
    Q=B@B.T
    heat=np.zeros_like(d)
    for i,p in enumerate(ps):
        for j,q in enumerate(ps):
            heat+=Q[i,j]*cross(a,b,d,p,q)
    return d,w,C,bd,U,price,ds,angular,heat/d,dip
def solve_joint(ang,gs,n,h,windows):
    d,w,C,bd,U,price,ds,angular,heat,dip=features(ang,gs,n,h,windows)
    z=cp.Variable(len(bd),nonneg=True)
    mult=cp.Variable(2,nonneg=True)
    D=cp.Variable((2,2),symmetric=True)
    penalty=0
    mat=np.repeat(C,h,axis=0)
    S=angular.ravel()*mult[0]+heat.ravel()*mult[1]+dip@cp.vec(D,order='C')-mat@z
    if windows and len(price):
        lam=cp.Variable(len(price),nonneg=True)
        S-=U.T@lam
        penalty=price@lam
    sel=w.ravel()>1.e-9
    y=w.ravel()[sel]
    scales=np.maximum(.02,np.sqrt(y/y.max()))
    obj=bd@z+penalty+(y/scales)@cp.pos(scales+cp.multiply(scales*d.ravel()[sel],S[sel]))
    prob=cp.Problem(cp.Minimize(obj),[D>>0])
    prob.solve(solver='CLARABEL',max_threads=2,tol_gap_abs=3e-7,tol_gap_rel=3e-7,tol_feas=3e-7)
    e,V=np.linalg.eigh(D.value)
    B=V*np.sqrt(np.maximum(0,e))
    return dict(solver='CLARABEL',n=n,h=h,windows=windows,raw=prob.value,status=prob.status,
        weights=mult.value.tolist(),mu=z.value.tolist(),dipole_factor=B.tolist(),min_before_repair=e[0],
        QG=lam.value.tolist() if windows and len(price) else [],window_parameters=ds)
def check_joint(ang,gs,sol,n,h):
    d,w,C,bd,U,price,ds,F,G,dip=features(ang,gs,n,h,sol['windows'])
    B=np.array(sol['dipole_factor'])
    a,b=sol['weights'];z=np.array(sol['mu']);lam=np.array(sol['QG'])
    R=1+d*(a*F+b*G+(dip@(B@B.T).ravel()-lam@U).reshape(d.shape)-(C@z)[:,None])
    return dict(n=n,h=h,C=bd@z+price@lam+np.sum(w*np.maximum(R,0)),price=bd@z,capacity=price@lam,positive=np.sum(w*np.maximum(R,0)))
def run(f,N):
    gs=fit(f,N,20,27,np.geomspace(.9,390.,10),0,2,rank=4,it=600,verbose=False)
    ang=train_ang(f,N,22,38,14,7,it=700)
    res=dict(case=f,N=N,heat=gs,angular=ang)
    for tag,rec,replay in [('heat',gs,evaluate_smooth),('angular',ang,replay_ang)]:
        rec['replay']=[dict(n=n,h=h,C=replay(rec,n,h)) for n,h in [(44,70),(72,104),(96,148)]]
        print(f,N,tag,rec['replay'],flush=True)
    for key,flag in [('combined',False),('combined_with_cap',True)]:
        sol=solve_joint(ang,gs,16,26,flag)
        sol['replay']=[check_joint(ang,gs,sol,n,h) for n,h in ([(44,70),(72,104),(96,148)] if not flag else [(44,70),(72,104)])]
        res[key]=sol
        print(f,N,key,sol['status'],sol['weights'],sol['replay'][-1],flush=True)
    return res
if __name__=='__main__':
    for f,N in CASES:
        res=run(f,N)
        (ROOT/(f+str(N)+'.json')).write_text(json.dumps(res,allow_nan=False))
