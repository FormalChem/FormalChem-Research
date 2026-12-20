"""Positive 3D shell trials with independent Bernstein angular profiles on orthogonal axes.

Each component is a probability density (L+1) B_{k,L}((1+a.omega)/2)
relative to uniform surface measure. Cross-axis Legendre factors follow by
the spherical addition theorem. Equal-radius self energy is included.
"""
import json
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path
from functools import lru_cache

import numpy as np
from scipy.optimize import minimize
from scipy.special import eval_legendre

HERE=Path(__file__).resolve().parent
POWERS=['4.8','4.7','4.65','4.6','4.55','4.5','4.45','4.4','4.3']
DEG=20
BASE=F(103,100)
NR=151


@lru_cache(None)
def moment(k,l,degree=DEG):
    # The beta(k+1,L-k+1) expectation of shifted Legendre P_l.
    return sum(F((-1)**(l-j)*comb(l,j)*comb(l+j,j)*comb(k+j,j),
                 comb(degree+j+1,j)) for j in range(l+1))


def optimize(s,axes,init,maxiter=460):
    _,nr,order=init.shape
    degree=order-1
    r=np.arange(nr)*np.log(float(BASE))
    root=np.exp((s-1)*(r-r.mean())/2)
    h=abs(r[:,None]-r[None,:])/2
    kernel=np.array([np.exp(-(2*l+1)*h)*np.cosh(s*h) for l in range(order)])
    # Subtract the denominator kernel analytically in the monopole channel.
    kernel[0]-=np.cosh((s-1)*h)
    moms=np.array([[float(moment(k,l,degree)) for k in range(order)] for l in range(order)])
    cross=eval_legendre(np.arange(order),0.)
    def fun(v):
        z=v.reshape(axes,nr,order)
        m=z.sum(axis=(0,2))
        A,B=m@root,m@(1/root)
        den=A*B
        if den<=0: return 1.,np.zeros_like(v)
        profiles=(z@moms.T).transpose(2,1,0).copy()
        field=kernel@profiles
        if axes>1:
            field=(1-cross[:,None,None])*field+cross[:,None,None]*field.sum(axis=2,keepdims=True)
        rel=np.sum(profiles*field)/den
        grad=2*(field.transpose(2,1,0)@moms)-rel*(B*root+A/root)[None,:,None]
        return rel,(grad/den).ravel()
    # Homogeneity permits unconstrained overall normalization and positive masses.
    v=init*root[None,:,None]
    v=v/max(v.max(),1e-100)
    res=minimize(fun,v.ravel(),jac=True,method='L-BFGS-B',bounds=[(0,None)]*v.size,
                 options=dict(maxiter=maxiter,ftol=2e-14,gtol=2e-10,maxcor=7,maxls=35))
    mass=res.x.reshape(v.shape)/root[None,:,None]
    mass/=mass.sum()
    return res.fun+1,mass


def rebuild(row,axes):
    z=np.zeros((axes,NR,DEG+1))
    for a,i,k,w in row['counts']: z[a,i,k]=w
    return z/z.sum()


def entry(z):
    counts=np.rint(z*10**13).astype(np.int64)
    return [[int(a),int(i),int(k),int(counts[a,i,k])] for a,i,k in zip(*np.nonzero(counts))]


def run(axes):
    path=HERE/f'shell_{axes}_axes.json'
    rows={} if not path.exists() else json.loads(path.read_text())['seeds']
    u=np.arange(NR)
    hi=None
    for power in POWERS:
        s=float(power)
        initials=[]
        if axes==1:
            m=np.zeros((1,NR,DEG+1))
            m[0,:,0]=np.exp(-((u-30)/12)**2)
            m[0,:,-1]=0.003*np.exp(-((u-109)/13)**2)
            radial=np.zeros_like(m)
            radial[0]=np.exp(-((u-60)/10)**2)[:,None]
            initials=[('polar',hi if hi is not None else m),('radial',radial)]
        else:
            ref=json.loads((HERE/'shell_1_axes.json').read_text())['seeds'][power]
            for name in ['polar','radial']:
                seed=rebuild(ref[name],axes)
                # Independent, non-collinear dipolar perturbations on two extra axes.
                for a in range(1,axes):
                    rot=np.roll(seed[0],a*4,axis=0)*(0.09+0.04*np.sin(u/9+a))[:,None]
                    seed[a]+=rot
                initials.append((name,seed))
            if hi is not None: initials.append(('continued',hi))
        rows[power]={}
        for name,seed in initials:
            value,z=optimize(s,axes,seed)
            if name=='polar' or name=='continued' and value<rows[power]['polar']['search_value']: hi=z
            rows[power][name]=dict(search_value=value,counts=entry(z))
        print(axes,power,{k:round(v['search_value'],9) for k,v in rows[power].items()},flush=True)
        path.write_text(json.dumps(dict(base=str(BASE),degree=DEG,radii=NR,axes=axes,seeds=rows),
                                   separators=(',',':'))+'\n')

if __name__=='__main__': run(int(sys.argv[1]))
