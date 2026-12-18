"""Finite translating shell trials and a positive piecewise-linear weight LP.

At each occupied radius, angular probability density (m+1)((1+sign*t)/2)^m
relative to uniform sphere measure. The Legendre moments follow by Rodrigues'
formula. Coulomb integrals between these polynomial densities are finite sums.
"""
import json
import math
from pathlib import Path
import numpy as np
from scipy.optimize import minimize,linprog

ratio=1.08
nr=31
rad=ratio**np.arange(nr)
deg=8
types=[0,2,-2,8,-8]
r=np.repeat(rad,len(types))
def moments(k):
    m=abs(k)
    return [(np.sign(k)**l if l else 1)*math.factorial(m)*math.factorial(m+1)/
            (math.factorial(m-l)*math.factorial(m+l+1)) if l<=m else 0 for l in range(deg+1)]
mom=np.tile([moments(k) for k in types],(nr,1))
small=np.minimum.outer(r,r)/np.maximum.outer(r,r)
pot=sum((small**l)*np.outer(mom[:,l],mom[:,l]) for l in range(deg+1))/np.maximum.outer(r,r)
v=r[:,None]*pot

def minimize_trial(h,init):
    # h=f(r)/r, throughout.
    num=(h[:,None]*v)
    mat=(num+num.T)/2
    def fun(x):
        mv=mat@x
        den=x@h
        q=(x@mv)/den
        return q,(2*mv-q*h)/den
    res=minimize(fun,init,jac=True,method='SLSQP',bounds=[(0,1)]*len(r),
                 constraints=[dict(type='eq',fun=lambda x:x.sum()-1,jac=lambda x:np.ones_like(x))],
                 options={'maxiter':180,'ftol':2e-11})
    x=np.maximum(0,res.x)
    x/=x.sum()
    return x,fun(x)[0]

def trial_profile(x):
    return (x*(v@x)).reshape(nr,-1).sum(1),x.reshape(nr,-1).sum(1)

def main():
    # Include separate radial-only optimizers and axially polarized initializations.
    trials=[]
    rng=np.random.default_rng(17)
    out={}
    for s in [3,4,4.3,4.5,4.6,4.7,4.8,5,6]:
        h=r**(s-1)
        records=[]
        for label in ['radial','opposite']:
            x=np.zeros((nr,len(types)))
            if label=='radial':
                x[:,0]=1/nr
            else:
                x[:nr//2,3]=.9*rng.uniform(.5,1.5,nr//2)
                x[nr//2:,4]=.01*rng.uniform(.5,1.5,nr-nr//2)
                x/=x.sum()
            x,val=minimize_trial(h,x.ravel())
            trials.append(x)
            records.append(float(val))
        out[str(s)]=records
        print(s,records,flush=True)
    # A fixed finite log window. Interpolate h linearly between the nodes.
    # A dilation by an integer step is evaluated exactly at nodes.
    # Variables are scaled around a power to avoid the dynamic range of h.
    starts=range(17)
    size=nr+len(starts)-1
    base=ratio**(3.5*np.arange(size))
    def lp(q):
        rows=[]
        for x in trials:
            n,d=trial_profile(x)
            for j in starts:
                row=np.zeros(size)
                row[j:j+nr]=(q*d-n)*base[j:j+nr]
                rows.append(row/max(abs(row)))
        return linprog(np.zeros(size),A_ub=rows,b_ub=np.zeros(len(rows)),
                       bounds=[(.001,1000)]*(size//2)+[(1,1)]+[(.001,1000)]*(size-size//2-1),
                       method='highs')
    trace=[]
    for iteration in range(4):
        lo,hi=.85,1.
        for _ in range(25):
            mid=(lo+hi)/2
            res=lp(mid)
            if res.success: lo=mid
            else: hi=mid
        fit=lp(lo)
        hnodes=fit.x*base
        adversary=1.
        for j in (0,8,16):
            h=np.repeat(hnodes[j:j+nr],len(types))
            h/=h[0]
            n0=np.argmin([((x*h)@(v@x))/(x@h) for x in trials])
            x,q=minimize_trial(h,trials[n0])
            trials.append(x)
            adversary=min(adversary,q)
        trace.append({'window_lp':lo,'new_adversary':adversary})
        print('spline',trace[-1],flush=True)
    Path('weight_trials.json').write_text(json.dumps({'q':str(ratio),'angular_degrees_signed':types,
        'radii':nr,'trial_values_only':out,'spline_exchange':trace,
        'spline_h':hnodes.tolist(),'trial_masses':np.array(trials).tolist()},indent=1)+'\n')
if __name__=='__main__': main()
