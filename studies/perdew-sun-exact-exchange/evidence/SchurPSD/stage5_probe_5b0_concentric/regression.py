from angular import *
from scipy.spatial.distance import cdist
from scipy.special import eval_legendre
def extra():
    z,w=roots_legendre(4)
    az=np.arange(8)*np.pi/4
    r,t,p=np.meshgrid([.15,.32,.65,.89],z,az,indexing='ij')
    r,t,p=[v.ravel() for v in (r,t,p)]
    x=np.column_stack([np.sqrt(1-t*t)*np.cos(p),np.sqrt(1-t*t)*np.sin(p),t])
    vol=np.tile(np.repeat(w,8),4)*r**2*np.pi/16
    s=np.sqrt(vol)*np.exp(-r*r)
    u,v,y=x.T
    for name,lst in [('shells_spd',[s,s*r,s*r*u,s*r*v,s*r*y,s*r*r*(3*y**2-1),s*r*r*u*v]),
                     ('shells_complex',[s,s*r**2,s*r*(u+1j*v),s*r*r*(u-1j*v)**2,s*r*t,s*r*r*v*t])]:
        U=np.linalg.qr(np.stack(lst,axis=1))[0]
        yield name,x*r[:,None],U,np.ones(U.shape[1]),vol
def compression(P):
    n=min(len(P)//2,6)
    # Matched radial indices in orthogonal angular blocks.
    A=P[:n,:n];B=P[n:2*n,n:2*n]
    E=np.eye(n)
    mine=lambda M: np.linalg.eigvalsh(M)[0]
    out={'channel_min':min(mine(T) for T in (A,B,E-A,E-B)),
         'row_defect':min(np.min(X.diagonal().real-np.sum(abs(X)**2,axis=1)) for X in (A,B)),
         'QG':min(mine((X*Y.conj()).real) for X in (A,B,E-A,E-B) for Y in (A,B,E-A,E-B))}
    t=np.stack([np.ones_like(A),A,B],axis=-1)
    out['entry_moment']=np.min(np.linalg.eigvalsh((t[...,None]*t[...,None,:].conj()).real))
    return out
def gate(params,rows):
    name,x,U,occ,vol=params
    P=(U*occ)@U.conj().T
    q=abs(P)**2; d=P.diagonal().real
    a=np.cbrt(d/vol)
    radius=np.linalg.norm(x,axis=1)
    dirs=x/np.where(radius>0,radius,1.)[:,None]
    dirs[radius==0]=[0,0,1]
    c=np.clip(dirs@dirs.T,-1,1);dist=cdist(x,x)
    base=.5/(1+dist)
    slacks=compression(P)
    def update(label,val):slacks[label]=min(slacks.get(label,np.inf),float(val))
    for row in rows:
        rec=row['angular'];gs=row['heat']; sol=row['combined'];a0=gs['a0']
        z=np.minimum(1,a/a0)
        Z=legvander(2*z-1,rec['J']-1)*np.sqrt(a[:,None])
        F=np.zeros_like(q)
        for l,H in enumerate(rec['H']):
            V=Z@H
            F+=(V@V.T)*eval_legendre(l,c)
        D=Z[:,:2]@np.array(sol['dipole_factor'])
        dip=(D@D.T)*c
        G=np.zeros_like(q)
        ps=np.array(gs['ps']);B=np.array(gs['B']);Q=B@B.T
        inv=1/(a[:,None]*a)
        for i,p in enumerate(ps):
            for j in range(i,len(ps)):
                rate=1/(1/(a[:,None]**2*p)+1/(a**2*ps[j]))
                K=Q[i,j]*inv*(rate/np.pi)**1.5*np.exp(-rate*dist**2)
                G+=K if i==j else K+K.T
        for label,mat in [('angular',F),('heat',G),('dipole',dip)]:
            update(label+'_pairing',np.sum(mat*q)/d.sum())
            # Matrices normalized by their own trace to avoid artificial scale differences.
            update(label+'_PSD',np.linalg.eigvalsh(mat)[0]/max(1.,np.trace(mat)))
        for key in ('combined','combined_with_cap'):
            fit=row[key]; u,v=fit['weights']
            mu=a*(bern(z,len(fit['mu'])-1)@np.array(fit['mu']))
            T=Z[:,:2]@np.array(fit['dipole_factor'])
            K=u*F+v*G+(T@T.T)*c
            R=base+K-.5*(mu[:,None]+mu)
            price=mu@d
            for lmb,(k,p,reverse,_) in zip(fit['QG'],fit['window_parameters']):
                # Individual rotations on arbitrary states use their own window trace.
                g=((1-z if reverse else z)**p)*((1+dirs[:,2])/2)**k
                cap=gates.capacity(g@d)
                update('angular_cap',cap-g@q@g)
                R-=lmb*np.outer(g,g)
                price+=lmb*cap
            update(key,(price+d@np.maximum(0,R)@d-np.sum(base*q))/d.sum())
            update('mu',min(mu))
    if not np.isfinite(list(slacks.values())).all() or min(slacks.values()) < -gates.TOL: raise ArithmeticError((name,slacks))
    return slacks
def main():
    rows=[json.loads((ROOT/(f+str(N)+'.json')).read_text()) for f,N in CASES]
    old=gates.regression()
    out={}
    for params in [*gates.states(),*extra()]:
        name=params[0]
        test=old['states'][name] if name in old['states'] else gates.physical_gate(*params)
        vals=gate(params,rows)
        out[name]=dict(passed=True,scope='projection_only' if 'projection_only' in test else 'partial_occupation',
            stage4_min=min(v for key in ('general_contraction','projection_only') for v in test.get(key,{}).values()),
            new_min=min(vals.values()),slacks=vals,guard=test.get('boundary_guard'))
        print(name,out[name]['new_min'],flush=True)
    (ROOT/'physical.json').write_text(json.dumps(dict(states=out,violations=0,tolerance=gates.TOL,
        finite_projection=10,finite_partial=2,additional_shell_slater=2,UEG_infinite_local_only=old['UEG_infinite_local_only'],
        stage4_separation=old['separation']),allow_nan=False))
if __name__=='__main__':main()
