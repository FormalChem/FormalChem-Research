"""Reprice the smooth primal's separating annular vectors on unrestricted pointwise dual rows."""
from pathlib import Path
import argparse
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'non_gram_obstruction'))
from dual import Annuli,base,modes,primitive


def rayset(heldout=False):
    groups=[]
    for tag in ['smooth_fit','overlap']:
        for i in range(2):
            path=HERE/(tag+'_cuts'+str(i)+'.npz')
            if not path.exists():continue
            with np.load(path) as z:
                # Largest separator per generation, plus a second independent eigenvector every third round.
                ind=[]
                for it in np.unique(z["iteration"][z["iteration"]<=30]):
                    which=np.flatnonzero(z['iteration']==it)
                    if heldout and tag=='smooth_fit' and it<=5:
                        ind.extend(which)
                    else:
                        ind.extend(which[:1+int(it%3==0)])
                groups.append((z['edges'],np.zeros(len(ind)),z['psi'][ind]))
    with np.load(HERE/'archived_spectrum.npz') as z:
        edges=z['edges'];v=z['worst_vector'];norm=np.sqrt(np.diff(edges**3)/(6*np.pi**2))
        groups.append((edges,v[:1],(v[1:]/norm)[None,:]))
    if heldout:
        for tag in ['positive_fit','cubic_fit','fine_cubic','cubic_enriched']:
            f=HERE/(tag+'_validation3.npz')
            if not f.exists():continue
            with np.load(f) as z:
                keep=z['rayleigh']<0
                groups.append((z['edges'],z['contact'][keep],z['psi'][keep]))
                keep=z['hom_rayleigh']<0
                groups.append((z['edges'],np.zeros(sum(keep)),z['hom_psi'][keep]))
    return groups


def columns(edges,v,psi,t,u):
    # For fixed theta, all profile products are constant between consecutive edges of both partitions.
    pts=np.unique(np.r_[edges,edges*t])
    mid=(pts[:-1]+pts[1:])/2
    def get(z):
        ids=np.searchsorted(edges,z,side='right')-1
        return psi[:,np.clip(ids,0,psi.shape[1]-1)]*((ids>=0)&(ids<psi.shape[1]))
    f=get(mid);g=get(mid/t)
    product=f*g+(f+g)*v[:,None]
    w=np.diff(primitive(pts[:,None],u[None,:]),axis=0)
    return (2*t*t*u)[:,None]*(w.T@product.T)


def setup():
    z=dict(np.load(HERE.parent/'non_gram_obstruction/repaired_dual.npz'))
    ar=dict(np.load(HERE.parent/'mellin_mod_converged.npz'))
    ann=Annuli(z['edges'])
    def block(t,u):
        b=base(t,u,z['knots'],ar)
        T=z['matrices']
        spec=ann.design(t,u)@T.reshape(len(T),-1).T
        return np.column_stack([b,spec*modes(np.array([t]))[:,0]])
    k=z['knots'];a,b=k[:-1],k[1:]
    hc=np.zeros_like(k)
    hc[:-1]+=4*np.pi*(b-a)*(2*a+b)/6
    hc[1:]+=4*np.pi*(b-a)*(a+2*b)/6
    return z,block,np.r_[1,hc,ar['c0'],z['matrices'][:,0,0]]


def optimize(tag,heldout=False):
    groups=rayset(heldout)
    z,block,cost=setup()
    shell_matrices=[]; shell_modes=[]
    oscf=HERE/'oscillating_crossing.npz'
    if heldout and oscf.exists():
        from gaussian_cap import pair_density
        with np.load(oscf) as bank:
            shell_r=np.r_[np.arange(.03,.451,.035),.52,.61,.73,.86,.99]
            shell_s=bank['scales']
            amp=shell_r*np.sqrt(shell_s)
            for om in np.unique(bank['phase']):
                pick=(bank['phase']==om)&(bank['weight']>0)
                if not np.any(pick):continue
                V=bank['vectors'][pick]*amp
                H=(V.T*bank['weight'][pick])@V
                shell_matrices.append(H/np.linalg.norm(H))
                shell_modes.append(om)
    def shells(t,u):
        if not shell_matrices:return np.zeros((len(u),0))
        widths=shell_s[:,None]**2+(shell_s/t)**2
        D=pair_density(u[:,None,None],shell_r[:,None],shell_r/t,widths)
        return (2*t*t*u[:,None])*np.einsum('uij,mij->um',D,shell_matrices)*np.cos(np.array(shell_modes)*np.log(t))
    c=np.r_[cost,np.concatenate([v*v for _,v,_ in groups]),np.zeros(len(shell_matrices))]
    def rows(tt,uu):
        return np.vstack([np.column_stack([block(t,uu),*[columns(ed,v,f,t,uu) for ed,v,f in groups],shells(t,uu)]) for t in tt])
    orig=np.load(HERE.parent/'mellin_mod_converged.npz')
    tt=np.unique(np.r_[orig['theta_grid'],np.geomspace(.001,.13,10),np.linspace(.13,1.,50)])
    uu=np.unique(np.r_[orig['u_grid'],.5*(orig['u_grid'][1:]+orig['u_grid'][:-1]),z['knots'][::4],4,10,30])
    feats=rows(tt,uu)
    t=np.repeat(tt,len(uu));sc=1/np.maximum(t**2,.0003)
    active=np.arange(0,len(t),9)
    for it in range(105):
        res=linprog(c,A_ub=csr_matrix(feats[active]*sc[active,None]),b_ub=-t[active]**3*sc[active],bounds=(0,None),
                    options={'threads':1,'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
        if not res.success:raise ValueError(res.message)
        v=(feats@res.x+t**3)*sc
        if max(v)<1e-8:break
        bad=np.flatnonzero(v>1e-8)
        active=np.unique(np.r_[active[res.ineqlin.residual<1e-5],bad[np.argsort(v[bad])[-220:]]])
    baseline=linprog(cost,A_ub=csr_matrix(feats[:,:len(cost)]*sc[:,None]),b_ub=-t**3*sc,
                     bounds=(0,None),options={'threads':1})
    assert baseline.success
    print('training theta,u',len(tt),len(uu),'base',baseline.fun,'augmented',res.fun,
          'rays',len(c)-len(cost),'active_new',np.count_nonzero(res.x[len(cost):]>1e-10),
          'max_scaled_residual',v.max(),flush=True)
    validation_t=np.unique(np.r_[.5*(tt[1:]+tt[:-1]),np.linspace(.101,.999,77),.00015])
    validation_u=np.unique(np.r_[.5*(uu[1:]+uu[:-1]),np.geomspace(.000021,.1,77),np.linspace(.103,2.3,101)])
    mx=-np.inf
    for th in validation_t:
        row=rows([th],validation_u)
        y=row@res.x+th**3
        j=np.argmax(y)
        if y[j]>mx:mx=y[j];point=(th,validation_u[j])
    print('midpoint validation theta,u',len(validation_t),len(validation_u),'positive_deficit',mx,'at',*point,flush=True)
    payload={}
    if shell_matrices:
        payload.update(shell_modes=shell_modes,shell_matrices=shell_matrices,shell_r=shell_r,shell_s=shell_s)
    for i,(ed,v,f) in enumerate(groups):
        payload.update({f'edges{i}':ed,f'contact{i}':v,f'profile{i}':f})
    np.savez_compressed(HERE/(tag+'.npz'),**payload,coef=res.x,cost=c,C=res.fun,baseline=baseline.fun,
                   validation_deficit=mx,validation_point=point,training_t=tt,training_u=uu,
                   prices=-res.ineqlin.marginals*sc[active],active=active,base_n=len(cost))


if __name__=='__main__':
    opt=argparse.ArgumentParser()
    opt.add_argument('--tag',default='refitted_dual')
    opt.add_argument('--heldout',action='store_true')
    q=opt.parse_args();optimize(q.tag,q.heldout)
