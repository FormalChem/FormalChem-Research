"""Reprice all fine annular tests, followed by the independent Gaussian directions."""
import numpy as np
from price_gaussians import Master, gaussian_tensor
from transfer import data, g_cost

def extra_columns(t,u,width,profiles):
    outer=(profiles[:,:,None]*profiles[:,None,:]).reshape(len(profiles),-1)
    atoms=gaussian_tensor(t,u,width).reshape(len(t)*len(u),-1)
    return -np.tile(u,len(t))[:,None]*(atoms@outer.T)

def main():
    src=np.load('fine_refined.npz'); grid=np.load('fine_transfer.npz'); pick=np.load('fine_priced.npz')
    gs=np.load('extra_gaussians.npz');gp=gs['extra'];width=gs['width']
    t,u,knots=grid['theta'],grid['u'],grid['knots']
    rays=src['rays'];om=src['omegas'];edges=src['edges']
    m,ann,rhs=data(t,u,edges,rays,om,knots,True)
    n=len(rays);na=ann.shape[1]
    reg=np.column_stack((ann,extra_columns(t,u,width,gp)))
    del ann
    costs=np.r_[rays[:,0]**2,np.zeros(len(om)+1),gp[:,0]**2]
    chosen=list(np.r_[pick['source_ids']-1,np.arange(n,na)])
    keep=np.zeros(len(costs),dtype=bool);keep[chosen]=True
    z=grid['coeff']
    seed=np.zeros((len(t),len(u)),dtype=bool);seed[::5,::5]=True;seed[-1,::3]=True
    tight=rhs-m@z[:m.shape[1]]-reg[:,chosen]@z[m.shape[1]:]>-1e-7
    base=np.r_[1.,g_cost(knots)]
    master=Master(m,reg[:,chosen],rhs,np.r_[base,costs[chosen]],np.flatnonzero(seed.ravel()|tight|(grid['prices']>0)))
    for stage,end in [('all_fine_transfer',na),('combined_transfer',len(costs))]:
        for it in range(50):
            price,z,deficit,du=master.fit()
            rc=costs[:end]-reg[:,:end].T@price
            print(stage,'iteration',it,'spectral columns',sum(keep),'matched_primal',rhs@price,'matched_dual',du,'max_pointwise_deficit',deficit,'minimum_ray_residual',rc.min(),flush=True)
            add=np.flatnonzero((rc < -2e-8)&~keep[:end])
            if not len(add): break
            add=add[np.argsort(rc[add])[:64]]
            chosen.extend(add);keep[add]=True
            master.directions(reg[:,add],costs[add])
        else:raise RuntimeError('incomplete spectral pricing')
        out=np.zeros(m.shape[1]+len(costs))
        out[:m.shape[1]]=z[:m.shape[1]];out[m.shape[1]+np.array(chosen)]=z[m.shape[1]:]
        np.savez_compressed(stage+'.npz',coeff=out,prices=price,dual=du,deficit=deficit,minimum_ray_residual=rc.min(),source='fine_refined.npz')
        multipliers=out[m.shape[1]:]
        nz=np.flatnonzero(multipliers[:n]>0)
        gz=np.flatnonzero(multipliers[na:]>0)
        hold=np.r_[multipliers[nz],multipliers[n:na]]
        worst=(-np.inf,0,0)
        th=np.unique(np.r_[t,(t[:-1]+t[1:])/2]);uh=np.unique(np.r_[u,(u[:-1]+u[1:])/2])
        for batch in np.array_split(th,10):
            mm,rr,hh=data(batch,uh,edges,rays[nz],om,knots,True)
            residual=hh-mm@out[:m.shape[1]]-rr@hold
            if len(gz): residual-=extra_columns(batch,uh,width,gp[gz])@multipliers[na:][gz]
            residual=residual.reshape(len(batch),len(uh))
            ij=np.unravel_index(residual.argmax(),residual.shape)
            worst=max(worst,(residual[ij],batch[ij[0]],uh[ij[1]]))
        print(stage,'free_alpha',out[0],'all_annular_rays',n,'active_annular_rays',len(nz),'active_extra_gaussians',len(gz),'low_freq_symbols',len(om),'holdout max deficit, theta, u',*worst,flush=True)
if __name__=='__main__':main()
