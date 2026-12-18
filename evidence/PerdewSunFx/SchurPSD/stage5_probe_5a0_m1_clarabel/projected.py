"""Clarabel PSD optimization in subspaces spanned by priced and active rays."""
from dual_probe import *
import clarabel as cb
def run():
    start=time.monotonic()
    z=np.load('dual.npz')
    np.savez('projected_start.npz',**dict(z))
    ar=Archive();k=z['k'];tt,uu=mesh(k);om=z['omega']
    t=np.repeat(tt,len(uu));u=np.tile(uu,len(tt))
    sc=np.maximum(.0005,t*t);b=-t**3/sc
    c0=np.r_[1.,hat_cost(k),ar.cost];n0=len(c0);sub=z['sub'];mult=z['price']
    W=[z['W'+j] for j in '012'];ds=[w.shape[1] for w in W]
    T=[np.empty((len(t),d*d)) for d in ds]
    base=np.empty((len(t),n0))
    for i,a in enumerate(tt):
        sl=slice(i*len(uu),(i+1)*len(uu));base[sl]=base_rows(a,uu,k,ar)/sc[sl,None]
        for j,(f,p) in enumerate([(raw,ar.p),(gaussian,ar.p),(yukawa,ar.y)]):
            T[j][sl]=(W[j].T@f(a,uu,p)@W[j]).reshape(len(uu),-1)*(a*a/sc[sl,None])
    cost=list(c0);cols=[base];nlin=n0;blocks=[];npsd=0;seed=list(z['X'])
    for mode in [0,1]:
        for kind,s in enumerate('012'):
            d=ds[kind];vs=z['v'+s];js=z['ids'+s];w=z['w'+s]
            chosen=np.argsort(-w)[:[12,5,4][kind]];col=[];ids=[]
            for a,(v,j) in enumerate(zip(vs,js)):
                if (a in chosen)!=bool(mode):continue
                vec=[v]
                if mode:
                    M=((mult*np.exp(1j*np.log(t[sub])*om[j]))@T[kind][sub]).reshape(d,d)
                    H=.5*(M+M.conj().T);H[0,0]+=1
                    e,U=np.linalg.eigh(H)
                    direction=U@((U.conj().T@v)*e/(np.maximum(e,0.)+.001))
                    direction-=v*np.vdot(v,direction)
                    direction/=np.linalg.norm(direction)
                    vec.extend([direction,U[:,0]])
                    npsd+=1
                else:nlin+=1
                blocks.append((kind,j,np.array(vec)))
                for l,vl in enumerate(vec):
                    for h,vh in enumerate(vec[:l+1]):
                        q=np.outer(vl.conj(),vh)
                        if l!=h:q=(q+q.conj().T)/np.sqrt(2)
                        col.append(q.ravel());cost.append(float(q[0,0].real));ids.append(j)
                        seed.append(w[a] if h==l==0 else 0.)
            if col:
                Q=np.stack(col);phase=np.log(t)[:,None]*om[ids]
                cols.append((T[kind]@Q.real.T)*np.cos(phase)-(T[kind]@Q.imag.T)*np.sin(phase))
    A=np.column_stack(cols);c=np.array(cost);n=len(c)
    initial=A@seed-b
    print('start',time.monotonic()-start,n,nlin,npsd,c@seed,max(initial),flush=True)
    rows=np.unique(np.r_[sub,np.flatnonzero(initial>-1.e-7)])
    hist=[]
    for it in range(24):
        conf=cb.DefaultSettings();conf.max_threads=2;conf.max_iter=60;conf.verbose=False
        conf.direct_solve_method='faer'
        conf.tol_gap_abs=conf.tol_gap_rel=conf.tol_feas=2e-9
        cones=[cb.NonnegativeConeT(len(rows)+nlin)]+[cb.PSDTriangleConeT(3) for _ in range(npsd)]
        sol=cb.DefaultSolver(sp.csc_matrix((n,n)),c,sp.vstack((sp.csc_matrix(A[rows]),-sp.eye(n)),format='csc'),np.r_[b[rows],np.zeros(n)],cones,conf).solve()
        x=np.array(sol.x);r=A@x-b
        info=dict(round=it,rows=len(rows),variables=n,psd_blocks=npsd,status=str(sol.status),objective=c@x,max_residual=max(sc*r),seconds=time.monotonic()-start)
        print(info,flush=True);hist.append(info)
        if not np.isfinite(x).all() or max(r)>100:break
        if max(r)<2.e-7:break
        use=rows[r[rows]>-1e-6]
        bad=np.flatnonzero(r>1.e-7);grid=r.reshape(len(tt),-1)
        wi=grid.argmax(0)*len(uu)+np.arange(len(uu))
        rows=np.unique(np.r_[use,sub,wi[r[wi]>1.e-7],bad[np.argsort(r[bad])[-135:]]])
        if time.monotonic()-start>142:break
    vlist=[[],[],[]];jlist=[[],[],[]];wlist=[[],[],[]]
    i=n0
    clean=np.maximum(x,0.)
    for h,j,V in blocks:
        if len(V)==1:
            vlist[h].append(V[0]);wlist[h].append(clean[i]);jlist[h].append(j);i+=1
        else:
            m=np.zeros((3,3));ix=np.tril_indices(3)
            m[ix]=x[i:i+6]/np.sqrt(1+(ix[0]!=ix[1]).astype(float))
            m=m+np.tril(m,-1).T;ev,R=np.linalg.eigh(m)
            m=(R*np.maximum(ev,0.))@R.T
            clean[i:i+6]=m[ix]*np.sqrt(1+(ix[0]!=ix[1]).astype(float));i+=6
            for e,v in zip(ev,R.T):
                if e>0:
                    vlist[h].append(v@V);wlist[h].append(e);jlist[h].append(j)
    report=dict(steps=hist,positive_part_objective=c@clean,positive_part_residual=max((A@clean-b)*sc))
    data=dict(k=k,X=clean[:n0],omega=om)
    for i in range(3):
        data['W'+str(i)]=W[i];data['ids'+str(i)]=np.asarray(jlist[i]);data['w'+str(i)]=np.asarray(wlist[i]);data['v'+str(i)]=np.asarray(vlist[i])
    np.savez('projected.npz',**data)
    Path('projected.json').write_text(json.dumps(report,allow_nan=False,indent=2));print(report['positive_part_objective'],report['positive_part_residual'])
if __name__=='__main__':run()
