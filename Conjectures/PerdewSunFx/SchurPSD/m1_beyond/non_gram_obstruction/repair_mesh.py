"""Increase radial hats by a cellwise envelope of positive sampled residuals; independently check."""
import numpy as np
from dual import HERE,Annuli,base,modes


def scan(z,tt,uu):
    with np.load(HERE.parent/'mellin_mod_converged.npz') as f: d=dict(f)
    A=Annuli(z['edges']); mx=np.full(len(uu),-np.inf);who=np.zeros(len(uu))
    mats=z['matrices']
    for t in tt:
        Q=np.tensordot(modes(np.array([t]))[:,0],mats,axes=1)
        err=t**3+base(t,uu,z['knots'],d)@z['base']+A.design(t,uu)@Q.ravel()
        who[err>mx]=t;mx=np.maximum(mx,err)
    i=int(np.argmax(mx))
    print('mesh',len(tt),len(uu),'largest residual',mx[i],who[i],uu[i],flush=True)
    return mx


def run():
    z=dict(np.load(HERE/'polished.npz'));tt=z['theta_train'];u=z['u_train'];k=z['knots']
    # Include the basis singularities in theta and sample both sides of each original radial knot.
    ee=z['edges'][1:]
    breaks=np.unique(np.r_[tt,ee[0]/ee]);ts=np.unique(np.r_[breaks,(breaks[1:]+breaks[:-1])/2])
    us=np.unique(np.concatenate([u,k,[28,35]]+[k[:-1]+w*np.diff(k) for w in [.12,.3,.5,.7,.88]]))
    mx=scan(z,ts,us)
    extra=np.zeros_like(k)
    which=np.searchsorted(k,us,side='right')-1
    for j in range(len(k)-1):
        mask=which==j
        if mask.any():extra[j:j+2]=np.maximum(extra[j:j+2],1.25*max(0,mx[mask].max())+3e-12)
    if np.max(mx[us>k[-1]])>0:raise ValueError('outside knots')
    extra[-1]=0
    # The extended profile is linearly continued to zero at the last knot.
    z['base'][1:-1]+=extra
    cost=4*np.pi*np.sum(np.diff(k)*(extra[:-1]*(2*k[:-1]+k[1:])+extra[1:]*(k[:-1]+2*k[1:]))/6)
    z['C']+=cost
    print('hat increment',cost,'objective',z['C'],flush=True)
    np.savez(HERE/'repaired_dual.npz',**z)
    # Shift all nodes independently of the preceding search meshes.
    testt=np.unique(np.r_[np.geomspace(.000121,.11983,57),
                          np.linspace(.11983,.99973,184)])
    testu=np.unique(np.r_[np.geomspace(1.011e-7,.07973,145),np.linspace(.07973,1.88761,287),
                          np.geomspace(1.88761,36.71,74)])
    scan(z,testt,testu)


if __name__=='__main__':run()
