"""Optimize a polarized shell population on a wider radial mesh."""
import json, math
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
def run():
    b=1.09
    nr=47
    degrees=[0,3,-3,12,-12,40,-40]
    # At each radius use smooth angular polynomials with opposing axes.
    rad=b**np.arange(nr)
    r=np.repeat(rad,len(degrees))
    mom=np.tile([[(-1 if k<0 and l%2 else 1)*math.prod((abs(k)-j)/(abs(k)+2+j) for j in range(l))
                  if l<=abs(k) else 0 for l in range(41)] for k in degrees],(nr,1))
    u=np.minimum.outer(r,r)/np.maximum.outer(r,r)
    pot=sum(u**l*np.outer(mom[:,l],mom[:,l]) for l in range(41))/np.maximum.outer(r,r)
    x=np.zeros((nr,len(degrees)))
    x[9:19,3]=1
    x[32:44,4]=.005
    x=x.ravel()/x.sum()
    mass=[]
    for s in [5,4.8,4.7,4.6,4.55,4.5]:
        root=r**((s-1)/2)
        inv=1/root
        raw=(root*r)[:,None]*pot*inv[None,:]
        mat=(raw+raw.T)/2
        def fun(y):
            p=y@root
            m=y@inv
            d=p*m
            mv=mat@y
            q=y@mv/d
            return q,(2*mv-q*(p*inv+m*root))/d
        y=x*root
        y/=y.sum()
        res=minimize(fun,y,jac=True,method='SLSQP',bounds=[(0,1)]*len(r),
                  constraints=[dict(type='eq',fun=lambda v:v.sum()-1,jac=lambda v:np.ones_like(v))],
                  options={'ftol':1e-11,'maxiter':250})
        x=np.maximum(res.x,0)*inv
        x/=x.sum()
        mass.append(x.tolist())
        print(s,res.fun,res.nit,res.success,flush=True)
        Path('polarized.json').write_text(json.dumps(dict(q=str(b),radii=nr,angular_degrees_signed=degrees,trial_masses=mass)))
if __name__=='__main__':run()
