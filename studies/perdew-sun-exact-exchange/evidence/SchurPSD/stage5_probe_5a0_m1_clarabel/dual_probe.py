"""Numerical exchange on the Stage 4 mesh with persistent HiGHS basis."""
import time, sys, json, os, resource
from pathlib import Path
import numpy as np
import highspy as hs
import scipy.sparse as sp
sys.path.insert(0,'../stage4_track_4b1_m1_infimum')
from search import Archive, raw, lag, hat_cost, meshes, base_rows, local_serial
local_serial()
S=Path('../stage4_track_4b1_m1_infimum')
def gaussian(t,u,p,m=4):
    a=p[:,None]; b=p*t*t; s=a*b/(a+b); U=u[:,None]
    r=m+1; d=1+r*len(p); out=np.zeros((len(u),d,d))
    z=U**2*s.ravel()
    pre=2*U*(s.ravel()/np.pi)**1.5*np.exp(-z)
    for n in range(m*2+1):
        v=(pre*lag(n,z)).reshape(len(u),len(p),len(p))
        for i in range(max(0,n-m),min(n,m)+1):
            j=n-i; out[:,1+i::r,1+j::r]=v*((s/a)**i*(s/b)**j)
    for i in range(r):
        for x,y,v in [(slice(1+i,None,r),0,p),(0,slice(1+i,None,r),b)]:
            z=U**2*v
            out[:,x,y]=2*U*(v/np.pi)**1.5*np.exp(-z)*lag(i,z)
    return out
def yukawa(t,u,y):
    a=y[:,None];b=y*t;U=u[:,None]
    out=np.zeros((len(u),1+len(y),1+len(y)))
    out[:,1:,0]=y*y*np.exp(-U*y)
    out[:,0,1:]=b*b*np.exp(-U*b)
    delta=abs(a-b).ravel()
    f=np.divide(-np.expm1(-U*delta),delta,out=np.broadcast_to(U,(len(u),delta.size)).copy(),where=delta>0)
    out[:,1:,1:]=(f*np.exp(-U*np.minimum(a,b).ravel())).reshape(len(u),len(y),len(y))*(a*b)**2/(a+b)
    return out/(2*np.pi)
def whiten(f,p,cut=1.e-6):
    gram=f(1.,np.array([1.e-12]),p)[0,1:,1:]/2e-12
    sc=1/np.sqrt(np.diag(gram))
    w,V=np.linalg.eigh((gram+gram.T)*.5*sc[:,None]*sc)
    keep=w>w.max()*cut
    W=np.zeros((len(gram)+1,1+keep.sum()));W[0,0]=1
    W[1:,1:]=sc[:,None]*V[:,keep]/np.sqrt(w[keep])
    return W
def mesh(k):
    _,t,_=meshes(2)
    return np.unique(np.r_[t,np.arange(.19,.25,.002),.9999]),np.unique(np.r_[k,k[:-1]+.5*np.diff(k)])
def fit(limit,seed=None,prefix='dual'):
    start=time.monotonic();elapsed=lambda:round(time.monotonic()-start,3)
    ar=Archive(); z=np.load(S/'.work/extended.npz')
    k=z['k'];tt,uu=mesh(k)
    t=np.repeat(tt,len(uu)); u=np.tile(uu,len(tt))
    sc=np.maximum(.0005,t*t);b=-t**3/sc
    om=np.arange(0.,20.01,.25)
    c0=np.r_[1.,hat_cost(k),ar.cost];n0=len(c0)
    W=[z['W'],whiten(gaussian,ar.p),whiten(yukawa,ar.y,1e-7)]
    ds=[w.shape[1] for w in W]
    T=[np.empty((len(t),d*d)) for d in ds]
    base=np.empty((len(t),n0))
    for i,a in enumerate(tt):
        sl=slice(i*len(uu),(i+1)*len(uu))
        base[sl]=base_rows(a,uu,k,ar)/sc[sl,None]
        for j,(f,p) in enumerate([(raw,ar.p),(gaussian,ar.p),(yukawa,ar.y)]):
            T[j][sl]=(W[j].T@f(a,uu,p)@W[j]).reshape(len(uu),-1)*(a*a/sc[sl,None])
    tags=[]; ids=np.array([],int)
    store=np.empty((len(t),n0+750),order='F');store[:,:n0]=base
    lp=hs.Highs()
    for key,v in [('output_flag',False),('threads',1),('solver','simplex'),('primal_feasibility_tolerance',1e-9),('dual_feasibility_tolerance',1e-9),('presolve','off')]:
        lp.setOptionValue(key,v)
    lp.addCols(n0,c0,np.zeros(n0),np.full(n0,np.inf),0,[],[],[])
    def add(batch):
        for kind in [0,1,2]:
            sub=[q for q in batch if q[0]==kind]
            if not sub:continue
            vec=np.stack([v for i,j,v in sub])
            Q=(vec.conj()[:,:,None]*vec[:,None,:]).reshape(len(vec),-1)
            phase=np.log(t)[:,None]*om[[j for i,j,v in sub]]
            C=(T[kind]@Q.real.T)*np.cos(phase)-(T[kind]@Q.imag.T)*np.sin(phase)
            idx=n0+len(tags);store[:,idx:idx+len(sub)]=C
            A=sp.csc_matrix(C[ids])
            lp.addCols(len(sub),abs(vec[:,0])**2,np.zeros(len(sub)),np.full(len(sub),np.inf),A.nnz,A.indptr,A.indices,A.data)
            tags.extend(sub)
    def rows(todo):
        nonlocal ids
        todo=np.setdiff1d(todo,ids)
        if len(todo):
            A=sp.csr_matrix(store[todo,:n0+len(tags)])
            lp.addRows(len(todo),np.full(len(todo),-np.inf),b[todo],A.nnz,A.indptr,A.indices,A.data)
            ids=np.r_[ids,todo]
        return len(todo)
    if seed:
        init=np.load(seed+'.npz')
        batch=[];weights=[]
        for kind,s in enumerate('012'):
            for j,v,w in zip(init['ids'+s],init['v'+s],init['w'+s]):
                if w>1e-13:
                    vv=np.linalg.norm(v)
                    batch.append((kind,j,v/vv));weights.append(w*vv**2)
        add(batch)
        r=store[:,:n0+len(tags)]@np.r_[init['X'],weights]-b
    else:
        use=z['w']>1e-13
        add([(0,int(z['omega'][j]*4),v) for j,v in zip(z['ids'][use],z['v'][use])])
        r=store[:,:n0+len(tags)]@np.r_[z['X'],z['w'][use]]-b
    print('ready',elapsed(),ds,len(tags),max(r),sum(r>-1.e-7),flush=True)
    rows(np.flatnonzero(r>-2e-7))
    if seed:rows(np.load('checkpoint.npz')['sub'])
    hist=[]
    for it in range(1001):
        for ex in range(75):
            lp.run()
            if lp.getModelStatus()!=hs.HighsModelStatus.kOptimal:
                print(lp.modelStatusToString(lp.getModelStatus()),flush=True)
                if ex==0 and it==0:
                    rows(np.arange(0,len(t),107));continue
                lp.setOptionValue('primal_feasibility_tolerance',5e-9)
                lp.setOptionValue('dual_feasibility_tolerance',5e-9)
                lp.setBasis();lp.run()
                if lp.getModelStatus()!=hs.HighsModelStatus.kOptimal:raise ArithmeticError(lp.getModelStatus())
            sol=lp.getSolution();x=np.asarray(sol.col_value);p=-np.asarray(sol.row_dual)
            r=store[:,:len(x)]@x-b
            bad=np.flatnonzero(r>5e-8)
            if not len(bad):break
            grid=r.reshape(len(tt),-1);wi=grid.argmax(0)*len(uu)+np.arange(len(uu))
            wj=grid.argmax(1)+np.arange(len(tt))*len(uu)
            if not rows(np.r_[wi[r[wi]>5.e-8],wj[r[wj]>5.e-8],bad[np.argsort(r[bad])[-120:]]]):
                if max(r)<4e-7:break
                if ex<25:lp.setBasis()
                else:raise ArithmeticError(max(r))
        else:raise ArithmeticError('exchange')
        sub=ids[p>0]; angle=np.log(t[sub])[:,None]*om
        mult=p[p>0,None]*np.column_stack((np.cos(angle),np.sin(angle)))
        cand=[];mins=[]
        for kind in (1,2):
            d=ds[kind];q=(mult.T@T[kind][sub]).reshape(2,len(om),d,d)
            a=q[0]+1j*q[1];H=(a+a.conj().transpose(0,2,1))*.5;H[:,0,0]+=1
            eig,V=np.linalg.eigh(H);mins.append(float(eig.min()))
            for j in range(len(om)):
                for l in range(2):
                    if eig[j,l]<-1.e-8:cand.append((eig[j,l],kind,j,V[j,:,l]))
        cand.sort(key=lambda a:a[0]);w=x[n0:]
        info=dict(round=it,objective=lp.getObjectiveValue(),min_eig=mins,active_rows=len(sub),rows=len(ids),rays=len(tags),active_rays=int(sum(w>1e-12)),max_residual=float(max(r*sc)),exchanges=ex,seconds=elapsed())
        hist.append(info)
        done=elapsed()>=limit or not cand or it==1000
        if it%5==0 or done:
            print(info,flush=True)
            data=dict(k=k,X=x[:n0],omega=om,price=p[p>0],sub=sub)
            for kind in range(3):
                use=[l for l,(i,j,v) in enumerate(tags) if i==kind and w[l]>0]
                data['W'+str(kind)]=W[kind];data['ids'+str(kind)]=np.array([tags[l][1] for l in use],int)
                data['v'+str(kind)]=np.array([tags[l][2] for l in use]).reshape(-1,ds[kind])
                data['w'+str(kind)]=w[use]
            np.savez(prefix+'.tmp.npz',**data);os.replace(prefix+'.tmp.npz',prefix+'.npz')
            Path(prefix+'_history.json').write_text(json.dumps(hist,allow_nan=False))
        if done:break
        if it%5==4:
            basis=lp.getBasis()
            drop=np.array([i for i in range(len(tags)-24) if basis.col_status[n0+i]==hs.HighsBasisStatus.kLower and w[i]==0.],int)
            if len(drop):
                lp.deleteCols(len(drop),n0+drop)
                keep=np.delete(np.arange(len(tags)),drop)
                store[:,n0:n0+len(keep)]=store[:,n0+keep]
                tags=[tags[l] for l in keep]
            drop=np.array([l for l,i in enumerate(ids) if r[i]<-1.e-6 and basis.row_status[l]==hs.HighsBasisStatus.kBasic],int)
            if len(drop):lp.deleteRows(len(drop),drop);ids=np.delete(ids,drop)
        batch=[]
        for kind,count in [(1,10),(2,3)]:
            batch.extend([(i,j,v) for e,i,j,v in cand if i==kind][:count])
        add(batch)
if __name__=='__main__':fit(float(sys.argv[1]),*sys.argv[2:])
