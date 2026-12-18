"""Dense mesh reoptimization with independently rescaled PSD modulation blocks and linear radial hats."""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack
from scipy.special import roots_legendre
from dual import HERE,Annuli,base,modes


def design(z,ts,us):
    with np.load(HERE.parent/'mellin_mod_converged.npz') as f: saved=dict(f)
    ann=Annuli(z['edges']); mats=z['matrices'].reshape(len(z['omega']),-1)
    G=[]
    for th in ts:
        b=base(th,us,z['knots'],saved)
        g=(ann.design(th,us)@mats.T)*modes(np.array([th]))[:,0]
        G.append(csr_matrix(np.column_stack([b,g])))
    return vstack(G,format='csr')


def solve():
    z=dict(np.load(HERE/'tail_dual.npz'))
    z['knots']=np.r_[z['knots'],np.geomspace(2.83,25.,81)]
    ts=np.unique(np.r_[np.geomspace(1e-4,.13,52),np.linspace(.13,1,180),z['theta_train']])
    us=np.unique(np.r_[0,np.geomspace(1e-6,.07,80),np.linspace(.07,1.6,170),
                       np.linspace(1.6,3,45),np.geomspace(3,20,25),z['u_train']])
    k=z['knots'];a,b=k[:-1],k[1:]
    hc=np.zeros_like(k);hc[:-1]+=4*np.pi*(b-a)*(2*a+b)/6;hc[1:]+=4*np.pi*(b-a)*(a+2*b)/6
    with np.load(HERE.parent/'mellin_mod_converged.npz') as f: c0=float(f['c0'])
    cost=np.r_[1,hc,c0,z['matrices'][:,0,0]]
    G=design(z,ts,us)
    t=np.repeat(ts,len(us));sc=1/np.maximum(t**2,.00005)
    active=np.arange(0,len(t),37)
    for it in range(100):
        res=linprog(cost,A_ub=G[active].multiply(sc[active,None]),b_ub=-(t[active]**3)*sc[active],
            bounds=(0,None),method='highs', options={'threads':1,'primal_feasibility_tolerance':1e-9,
                                                      'dual_feasibility_tolerance':1e-9})
        if not res.success: raise RuntimeError(res.message)
        d=(G@res.x+t**3)*sc
        if d.max()<7e-9:break
        bad=np.flatnonzero(d>6e-9)
        active=np.unique(np.r_[active[res.ineqlin.residual<3e-6],bad[np.argsort(d[bad])[-260:]]])
    z2=dict(z)
    L=len(k)+2
    z2['base']=res.x[:L]
    z2['matrices']=z['matrices']*res.x[L:,None,None]
    z2['theta_train']=ts;z2['u_train']=us;z2['C']=res.fun
    np.savez(HERE/'polished.npz',**z2)
    print('fitted',len(ts),len(us),it,res.fun,float((d/sc).max()),flush=True)
    # Midpoints are disjoint from all training theta and u values, except for rounding.
    midt=(ts[:-1]+ts[1:])/2;midu=(us[:-1]+us[1:])/2
    t=np.repeat(midt,len(midu));d=design(z,midt,midu)@res.x+t**3
    j=int(np.argmax(d))
    print('midpoint',len(midt),len(midu),float(d[j]),float(t[j]),float(midu[j%len(midu)]),flush=True)


def cloud():
    z=np.load(HERE/'polished.npz')
    with np.load(HERE.parent/'mellin_mod_converged.npz') as s: ar=dict(s)
    # Gaussian test cells centered at distinct positions with individual scale labels.
    # At each k the angular integral of phase differences is exactly sinc(k distance).
    # Positive radial quadrature approximates the spatially smeared Gram matrix.
    rng=np.random.default_rng(418)
    pos=rng.normal(size=(32,3))*rng.choice([.16,.65,1.5],(32,1))
    mark=np.exp(rng.uniform(np.log(.12),np.log(1.7),len(pos)))
    dif=pos[:,None]-pos[None,:];R=np.linalg.norm(dif,axis=-1)
    
    # Splitting at every band jump permits order comparison.
    ann=Annuli(z['edges'])
    edges=np.unique(np.r_[0,mark[:,None].__mul__(ann.edges).ravel(),100.])
    edges=edges[edges<=100.]
    def matrices(k):
        v=k/mark
        Z=np.zeros((len(mark),ann.n)); Z[:,0]=1
        i=np.searchsorted(ann.edges[1:],v,side='right'); rg=i<len(ann.norm)
        Z[np.nonzero(rg)[0],1+i[rg]]=1/ann.norm[i[rg]]
        Z[~rg,-1]=v[~rg]**-2/ann.tail_norm
        dt=np.log(mark[:,None]/mark[None,:])
        out=sum(np.cos(om*dt)*(Z@mat@Z.T) for om,mat in zip(z['omega'],z['matrices']))
        p=ar['p_even']
        t=v[:,None]**2/(4*p)
        from refit import hermite_kernel_elem
        tr=cloud.norm
        ZE=np.column_stack([np.ones(len(v)),(np.exp(-t)[:,:,None]*t[:,:,None]**np.arange(3)).reshape(len(v),-1)/tr])
        ay=ar['a_yuk']
        ZY=np.column_stack([np.ones(len(v)),(ay**2/(v[:,None]**2+ay**2))/(ay**3/(8*np.pi))**.5])
        for nm,me,my in zip(ar['mod_names'],ar['ME_by_m'],ar['MY_by_m']):
            if not np.any(me) and not np.any(my):continue
            mod=1 if nm=='base' else np.cos(float(nm[3:])*dt) if nm.startswith('cos') else np.exp(-float(nm[3:])*dt**2)
            out+=z['base'][-1]*mod*(ZE@me@ZE.T+ZY@my@ZY.T)
        return out*np.sinc(k*R/np.pi)/np.outer(mark,mark)
    from refit import hermite_kernel_elem
    cloud.norm=np.array([hermite_kernel_elem(p,j,p,j,1.,np.array(0.))**.5 for p in ar['p_even'] for j in range(3)])
    for order in (2,4):
        q,w=roots_legendre(order);G=np.zeros_like(R)
        for a,b in zip(edges[:-1],edges[1:]):
            for node,wt in zip(q,w):
                k=.5*((b-a)*node+b+a)
                G+=.5*(b-a)*wt*k**2/(2*np.pi**2)*np.exp(-.12**2*k*k)*matrices(k)
        eig=np.linalg.eigvalsh(G)
        print('cloud',len(mark),'quadrature',order,'minimum',eig[0],'maximum',eig[-1],flush=True)


if __name__=='__main__':
    solve();cloud()
