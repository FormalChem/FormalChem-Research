"""Continue one dictionary with a persistent, single-thread HiGHS simplex basis."""
import argparse, json
import numpy as np
from scipy.optimize._highspy._core import _Highs, HighsStatus, HighsModelStatus
from scipy import linalg
from scipy.sparse import csr_matrix
from solve import Model, modes, TARGET

class IncrementalLP:
    def __init__(self,model):
        self.model=model
        self.h=_Highs()
        for k,v in [('output_flag',False),('threads',1),('solver','simplex'),('primal_feasibility_tolerance',1e-8),('dual_feasibility_tolerance',1e-8)]:
            assert self.h.setOptionValue(k,v)==HighsStatus.kOk
        n=len(model.e); empty=np.empty(0,dtype=np.int32)
        self.h.addCols(n,-model.e/model.scale,np.zeros(n),np.full(n,np.inf),0,np.zeros(n+1,dtype=np.int32),empty,np.empty(0))
        self.scales=[];self.rhs=[];self.seen=0
        self.insert(model.base,np.ones(len(model.base)))

    def insert(self,rows,rhs):
        for start in range(0,len(rhs),128):
            b=np.asarray(rows[start:start+128])/self.model.scale
            scale=np.maximum(abs(b).max(axis=1),1e-9)
            self.scales.extend(scale)
            upper=np.asarray(rhs[start:start+128])/scale
            self.rhs.extend(rhs[start:start+128])
            m=csr_matrix(b/scale[:,None])
            code=self.h.addRows(len(upper),np.full(len(upper),-np.inf),upper,m.nnz,m.indptr,m.indices,m.data)
            if code==HighsStatus.kError: raise RuntimeError(str(code))

    def fit(self):
        mod=self.model
        self.insert(mod.cutrows[self.seen:],mod.rhs[self.seen:])
        self.seen=len(mod.cutrows)
        self.h.run()
        status=self.h.getModelStatus()
        if status!=HighsModelStatus.kOptimal: raise RuntimeError(str(status))
        z=self.h.getSolution()
        y=-np.asarray(z.row_dual)/self.scales
        w=np.asarray(z.col_value)/mod.scale
        return w,y,np.dot(self.rhs,y),min(z.col_dual)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--seed',default='fine.npz')
    p.add_argument('--tag',default='fine_refined')
    p.add_argument('--rounds',type=int,default=24)
    a=p.parse_args()
    src=np.load(a.seed)
    kw=json.loads(str(src['kw']));mod=Model(**kw)
    for o in src['omegas']:mod.add_symbol(o)
    for v in src['rays']:mod.add_ray(v)
    lp=IncrementalLP(mod)
    om=np.linspace(0,80,1601);symbol=mod.symbol(om)
    trace=[];average=None
    for it in range(a.rounds+1):
        w,y,dual,rc=lp.fit()
        val=mod.e@w
        mat=mod.form(w)
        spectrum=linalg.eigvalsh(mat)
        sym=2*w[:mod.d].sum()+symbol@w[mod.d:].reshape(mod.ns,mod.j).sum(axis=1)
        row=dict(step=it,energy=val,dual=dual,scaled_rc_min=rc,eigenvalue=spectrum[0],symbol_min=sym.min(),omega=om[sym.argmin()],nray=len(mod.rays))
        trace.append(row)
        print(json.dumps(row),flush=True)
        done=val<TARGET or it==a.rounds
        if it%3==0 or done:
            np.savez_compressed(a.tag+'.npz',w=w,y=y,rays=mod.rays,omegas=mod.omegas,edges=mod.edges,kw=json.dumps(kw),trace=json.dumps(trace),row_types=mod.row_types)
        if done: break
        if sym.min()<-1e-8 and all(abs(om[sym.argmin()]-o)>.02 for o in mod.omegas):mod.add_symbol(om[sym.argmin()])
        fresh=[]
        for ev,v in modes(mat,mod):
            if not any(abs(v@u)>.998 for u in fresh): fresh.append(v)
        # The averaged primal produces directions common to several LP extremes.
        average=mat if average is None else .60*average+.40*mat
        for trial in (average,mat):
            for upper in (45,180):
                ix=np.r_[0,1+np.flatnonzero((mod.edges[:-1]>np.log(.8))&(mod.edges[:-1]<np.log(upper)))]
                small=trial[np.ix_(ix,ix)]
                scale=1/np.sqrt(np.maximum(abs(np.diag(small)),1e-5))
                e,q=linalg.eigh(scale[:,None]*small*scale,subset_by_index=[0,3])
                for score,z in zip(e,q.T):
                    if score>=-1e-8: continue
                    full=np.zeros(mod.n+1)
                    full[ix]=z*scale
                    full/=np.linalg.norm(full)
                    if not any(abs(full@u)>.998 for u in fresh): fresh.append(full)
        for v in fresh: mod.add_ray(v)
if __name__=='__main__': main()
