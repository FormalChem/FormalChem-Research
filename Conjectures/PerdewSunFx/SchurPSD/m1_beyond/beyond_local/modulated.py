"""Matched 14-modulation column generation with and without three-point cuts.
Separate baseline and augmented fits start from the same 8-modulation archive.
Positive midpoint residuals disqualify either fit as a continuum certificate.
"""
import sys
import numpy as np
from scipy.optimize import linprog
from level_windows import DATA,sign_price,kernel_mark
from refit import SavedRays,hats
from triangle_extension import atomic_ordered,DualCut


def solve_modulated(cut,base_rounds=45,paired_rounds=45):
    with np.load(DATA/'mellin_mod_converged.npz') as d:
        original=dict(d)
    basis=SavedRays(original)
    ts,us=original['theta_grid'],original['u_grid']
    knots=original['u_knots']
    groups=['base','cos0.5','cos1.0','cos1.5','cos2.0','cos2.8','cos3.5','cos4.8','cos6.0',
            'cos9.0','gau0.1','gau0.3','gau1.0','gau3.0']
    def build(tt,uu):
        t,u=np.broadcast_arrays(tt[:,None],uu)
        tensor=[basis.tensors(th,uu) for th in tt]
        blocks=[]
        for kind in (0,1):
            block=np.concatenate([z[kind] for z in tensor],axis=2)
            blocks.append(np.ascontiguousarray(block.reshape(-1,t.size)))
        mt=np.array([np.ones(t.size) if n=='base' else np.cos(float(n[3:])*np.log(t.ravel()))
                     if n.startswith('cos') else np.exp(-float(n[3:])*np.log(t.ravel())**2) for n in groups])
        local=np.column_stack(((t**3*(1+t)*u).ravel(),
                               np.vstack([hats(uu,knots)+th**6*hats(th*uu,knots) for th in tt])))
        return t.ravel(),u.ravel(),blocks,mt,local
    t,u,blocks,mt,local=build(ts,us)
    a,b=knots[:-1],knots[1:]
    hc=np.zeros(len(knots))
    hc[:-1]+=4*np.pi*(b-a)*(2*a+b)/6
    hc[1:]+=4*np.pi*(b-a)*(a+2*b)/6
    cost=np.r_[1.,hc]
    def column(tag,blocks,mt):
        kind,j,v=tag
        return -mt[j]*(np.outer(v,v).ravel()@blocks[kind])
    initial=[(kind,groups.index(name),vec) for name,kind,v in basis.groups for vec in v]
    edges=[.06,.13,.26,.38,.49,.52,.72,.94,1.5,2.5]

    def optimize(tags,rounds,augmented):
        tags=list(tags)
        cols=[column(tag,blocks,mt) for tag in tags]
        extra=(list(cut) if isinstance(cut,(tuple,list)) else [cut]) if augmented else []
        scale=1/np.maximum(t**3,1.e-4)
        for it in range(rounds+1):
            mat=np.column_stack([local,*cols,*[f(t,u) for f in extra]])
            c=np.r_[cost,[v[0]**2 for _,_,v in tags],np.ones(len(extra))]
            res=linprog(c,A_ub=-mat*scale[:,None],b_ub=-scale*t**3,bounds=(0,None),method='highs',
                        options={'primal_feasibility_tolerance':3e-9,'dual_feasibility_tolerance':3e-9})
            assert res.success,res.message
            if sys.stderr.isatty() and (it%10==0 or it==rounds):
                print(f"14 modulations, nonlocal={augmented}, round {it}/{rounds}, C={res.fun:.10f}",
                      file=sys.stderr,flush=True)
            mu=np.maximum(0.,-res.ineqlin.marginals)*scale
            if it==rounds:
                return tags,extra,res
            candidates=[]
            for kind,block in enumerate(blocks):
                size=int(np.sqrt(len(block)))
                packed=(block@(mt*mu).T).T.reshape(-1,size,size)
                h=(packed+packed.transpose(0,2,1))/2
                h[:,0,0]+=1.
                val,vec=np.linalg.eigh(h)
                for j in range(len(groups)):
                    for k in range(2):
                        if val[j,k]<-3e-7:
                            candidates.append((val[j,k],kind,j,vec[j,:,k]))
            candidates.sort(key=lambda item:item[0])
            for _,kind,j,v in candidates[:6]:
                tag=(kind,j,v)
                cols.append(column(tag,blocks,mt))
                tags.append(tag)
            if augmented and it%9==0:
                q=DualCut(edges,2.,atomic_ordered((mu,t,u)))
                if mu@q(t,u)>1.00001:
                    extra.append(q)
                knots2=np.geomspace(.14,2.1,70)
                price,amp=sign_price(mu,t,u,knots2,652+it)
                if price>1.00001:
                    extra.append(lambda x,y,v=amp,k=knots2:kernel_mark(v,k,x,y))
            if it%10==9 and len(tags)>200:
                active=np.flatnonzero(res.x[len(cost):len(cost)+len(tags)-min(6,len(candidates))]>1e-12)
                keep=sorted(set(active)|set(range(max(0,len(tags)-36),len(tags))))
                tags=[tags[i] for i in keep]
                cols=[cols[i] for i in keep]
        raise RuntimeError('empty iteration range')

    warm,_,warm_fit=optimize(initial,base_rounds,False)
    baseline=optimize(warm,paired_rounds,False)
    improved=optimize(warm,paired_rounds,True)
    tc,uc,check,mc,locc=build((ts[:-1]+ts[1:])/2,(us[:-1]+us[1:])/2)
    def summary(out):
        tags,extra,res=out
        x=res.x
        residual=tc**3-locc@x[:len(cost)]
        for tag,amount in zip(tags,x[len(cost):]):
            if amount:
                residual-=amount*column(tag,check,mc)
        for f,amount in zip(extra,x[len(cost)+len(tags):]):
            residual-=amount*f(tc,uc)
        idx=residual.argmax()
        return res.fun,len(tags),len(extra),residual[idx],tc[idx],uc[idx]
    return warm_fit.fun,summary(baseline),summary(improved)
