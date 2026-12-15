"""Add continuous Gaussian-profile tests priced directly on the unrestricted LP."""
import argparse
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import csr_matrix,hstack
from scipy.optimize._highspy._core import _Highs, HighsStatus, HighsModelStatus
from transfer import data

def gaussian_tensor(theta,u,width):
    v=width**2
    out=np.zeros((len(theta),len(u),len(v)+1,len(v)+1))
    def heat(var): return np.exp(-.5*u[:,None,None]**2/var)/(2*np.pi*var)**1.5
    for i,t in enumerate(theta):
        var=v[:,None]+v[None,:]/t**2
        q=t**2*heat(var)
        out[i,:,1:,1:]=q+q.transpose(0,2,1)
        b=t**2*(heat(v[:,None])+heat(v[:,None]/t**2))[:,:,0]
        out[i,:,0,1:]=out[i,:,1:,0]=b
    return out.reshape(-1,len(v)+1,len(v)+1)

class Master:
    def __init__(self,fm,regular,rhs,c,seed):
        self.fm=fm;self.reg=regular;self.rhs=rhs
        self.fdim=fm.shape[1]
        self.h=_Highs()
        for k,v in [('threads',1),('output_flag',False),('solver','simplex'),('primal_feasibility_tolerance',2e-9),('dual_feasibility_tolerance',2e-9)]:
            assert self.h.setOptionValue(k,v)==HighsStatus.kOk
        lb=np.zeros(len(c));lb[0]=-np.inf
        self.h.addCols(len(c),c,lb,np.full(len(c),np.inf),0,np.zeros(len(c)+1,np.int32),np.empty(0,np.int32),np.empty(0))
        self.ids=[];self.mask=np.zeros(len(rhs),dtype=bool)
        self.rows(seed)
    def rows(self,idx):
        m=hstack((self.fm[idx],csr_matrix(self.reg[idx])),format='csr')
        status=self.h.addRows(len(idx),self.rhs[idx],np.full(len(idx),np.inf),m.nnz,m.indptr,m.indices,m.data)
        if status==HighsStatus.kError:raise RuntimeError(str(status))
        self.ids.extend(idx);self.mask[idx]=True
    def directions(self,cols,cost):
        addition=csr_matrix(cols[self.ids].T)
        status=self.h.addCols(len(cost),cost,np.zeros(len(cost)),np.full(len(cost),np.inf),addition.nnz,addition.indptr,addition.indices,addition.data)
        if status==HighsStatus.kError: raise RuntimeError(str(status))
        self.reg=np.column_stack((self.reg,cols))
    def fit(self):
        for it in range(60):
            self.h.run()
            status=self.h.getModelStatus()
            if status!=HighsModelStatus.kOptimal:
                missing=np.flatnonzero(~self.mask)
                if "Unbounded" in str(status) and len(missing):
                    self.rows(missing[::max(1,len(missing)//1000)])
                    continue
                raise RuntimeError(str(status))
            z=self.h.getSolution();coeff=np.array(z.col_value)
            deficit=self.rhs-self.fm@coeff[:self.fdim]-self.reg@coeff[self.fdim:]
            add=np.flatnonzero((deficit>2e-8)&~self.mask)
            if deficit.max()<3e-8 or not len(add): break
            self.rows(add[np.argsort(deficit[add])[-400:]])
        else: raise RuntimeError('pricing unfinished')
        mass=np.zeros(len(self.rhs));mass[self.ids]=z.row_dual
        return mass,coeff,deficit.max(),self.h.getObjectiveValue()

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--rounds',type=int,default=14)
    a=p.parse_args()
    src=np.load('gaussian_transfer.npz');t=src['theta'];u=src['u'];knots=src['knots']
    width=np.geomspace(.024,2.4,16)
    tensor=gaussian_tensor(t,u,width)
    gram=(2*np.pi*(width[:,None]**2+width[None,:]**2))**-1.5
    regular=src['rays']; edges=src['edges']; om=src['omega']
    fm,reg,rhs=data(t,u,edges,regular,om,knots,True)
    seed=np.zeros((len(t),len(u)),dtype=bool);seed[::5,::5]=True;seed[-1,::3]=True
    z=src['coeff']
    tight=rhs-fm@z[:fm.shape[1]]-reg@z[fm.shape[1]:]>-1e-7
    master=Master(fm,reg,rhs,src['cost'],np.flatnonzero(seed.ravel()|tight|(src['prices']>0)))
    rays=[];ur=np.tile(u,len(t))
    for it in range(a.rounds+1):
        mass,z,d,du=master.fit()
        H=((mass*ur)@tensor.reshape(len(rhs),-1)).reshape(len(width)+1,-1)
        H[0,0]+=1
        tests=[];mins=[]
        for ids in (np.arange(17),np.arange(1,17),np.arange(0,11),np.arange(5,17)):
            g=np.zeros_like(H);g[0,0]=1.;g[1:,1:]=gram
            sub=np.ix_(ids,ids)
            e,v=eigh(H[sub],g[sub],subset_by_index=[0,2]);mins.append(e[0])
            for val,q in zip(e,v.T):
                if val>=-1e-9:continue
                full=np.zeros(17);full[ids]=q
                # Bound individual columns for numerical scaling.
                full/=max(abs(full))
                if any(abs(full@r)/np.linalg.norm(full)/np.linalg.norm(r)>.99999 for r in tests):continue
                tests.append(full)
        print('round',it,'finite_primal',rhs@mass,'finite_dual',du,'max_deficit',d,'min_gaussian_H',min(mins),'free_alpha',z[0],'additional_rays',len(rays),flush=True)
        np.savez_compressed('extra_gaussians.npz',width=width,extra=np.array(rays),pointwise_coeff=z,prices=mass,dual=du,deficit=d)
        if not tests or it==a.rounds:break
        new=np.array(tests);rays.extend(tests)
        cols=-ur[:,None]*(tensor.reshape(len(ur),-1)@(new[:,:,None]*new[:,None,:]).reshape(len(new),-1).T)
        master.directions(cols,new[:,0]**2)
    worst=(-np.inf,0,0)
    th=np.unique(np.r_[t,(t[:-1]+t[1:])/2]);uh=np.unique(np.r_[u,(u[:-1]+u[1:])/2])
    for batch in np.array_split(th,10):
        m,r,d=data(batch,uh,edges,regular,om,knots,True)
        nr=np.array(rays)
        extra=gaussian_tensor(batch,uh,width).reshape(len(d),-1)@(nr[:,:,None]*nr[:,None,:]).reshape(len(nr),-1).T
        full=np.column_stack((r,-np.tile(uh,len(batch))[:,None]*extra))
        short=(d-m@z[:m.shape[1]]-full@z[m.shape[1]:]).reshape(len(batch),len(uh))
        ij=np.unravel_index(short.argmax(),short.shape)
        worst=max(worst,(short[ij],batch[ij[0]],uh[ij[1]]))
    print('holdout max deficit, theta, u',*worst,flush=True)
if __name__=='__main__': main()
