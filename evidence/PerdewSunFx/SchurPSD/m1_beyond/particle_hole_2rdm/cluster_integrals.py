"""Continuum two-ball cluster integral for a core/halo and a random projector."""
import json
from pathlib import Path

import numpy as np
from scipy.stats import qmc

from multiscale_clusters import kappa_pair
from projector_moments import states

OUT=Path(__file__).resolve().parent
a=.20


def directions(u,v):
    z=2*u-1
    r=np.sqrt(1-z*z)
    return np.column_stack((r*np.cos(2*np.pi*v),r*np.sin(2*np.pi*v),z))


def fractions(center,R,sites):
    d=np.linalg.norm(center[:,None,:]-sites[None,:,:],axis=-1)
    big=R[:,None]
    # Exact fraction of a site ball inside a template ball. The middle formula
    # only applies to transverse spherical caps.
    f=np.zeros_like(d)
    internal=d<=abs(big-a)
    f[:]=np.where(internal,np.minimum(big/a,1)**3,0)
    m=(d<big+a)&(~internal)
    i,j=np.where(m)
    rr=R[i]
    dd=d[i,j]
    f[i,j]=(rr+a-dd)**2*(dd*dd+2*dd*(rr+a)-3*(rr-a)**2)/(16*a**3*dd)
    return np.clip(f,0,1)


def evaluate(sites,U,seed,power):
    rho=np.sum(abs(U)**2,axis=1)
    N=U.shape[1]
    cdf=np.cumsum(rho)/rho.sum()
    weights=np.einsum('ij,ik->ijk',U.conj(),U).reshape(len(U),-1)
    kappa=2*kappa_pair(2.)
    points=qmc.Sobol(10,scramble=True,seed=seed).random_base2(power)
    total=np.zeros(2)
    for q in np.array_split(points,len(points)//512):
        idx=np.searchsorted(cdf,q[:,0])
        x=sites[idx]+a*np.cbrt(q[:,1,None])*directions(q[:,2],q[:,3])
        u=q[:,4]
        R=u/(1-u)
        z=x-R[:,None]*np.cbrt(q[:,5,None])*directions(q[:,6],q[:,7])
        f=fractions(z,R,sites)
        g=fractions(z+2*R[:,None]*directions(q[:,8],q[:,9]),R,sites)
        d1,d2=f@rho,g@rho
        Q=d1+d2
        fc=np.floor(Q)+(Q-np.floor(Q))**2
        cap=np.minimum(2*d1*d2,.5*fc)
        exact=2*np.einsum('ij,ij->i',(f@weights).conj(),g@weights).real
        # Sampling one anchor is enough; the two cells have identical laws.
        # The sampling density of the center is Q/(N*|Omega_R|) after the
        # unlabelled-pair symmetry. dR/R²=du/u².
        iw=N*(8*np.pi/3)/(2*kappa*u*u*Q)
        total+=np.array([iw@exact,iw@cap])
    return total/len(points)


def main():
    audit=json.loads((OUT/'projector_moments.json').read_text())
    out={}
    for name,sites,U,_ in states():
        if name not in ['core_halo','random_3D','Lane_sample']:
            continue
        rho=np.sum(abs(U)**2,axis=1)
        I=rho**(4/3)@np.ones(len(U))/(4*np.pi*a**3/3)**(1/3)
        numerical={str(seed):(evaluate(sites,U,seed,16)/I).tolist() for seed in [139,539,861,1329]}
        out[name]=dict(analytical_X_over_I=audit[name]['physical_uniform_ball_basis']['X_over_I'],
                       scrambled_Sobol_ordered_X_and_cap_over_I=numerical)
        print(name,out[name],flush=True)
    (OUT/'cluster_integrals.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    main()
