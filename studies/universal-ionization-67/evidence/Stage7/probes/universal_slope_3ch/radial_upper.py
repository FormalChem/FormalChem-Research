"""Rational trial measure at s=4. Each mass is uniform on its sphere."""
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

def run():
    r=1.025**np.arange(61)
    d=r**3
    k=(r[:,None]**4+r[None,:]**4)/(2*np.maximum.outer(r,r))
    def value(m):
        num=m@k@m
        den=m@d
        return num/den, (2*k@m-d*num/den)/den
    result=minimize(value,np.ones(len(r))/len(r),jac=True,method='SLSQP',bounds=[(0,1)]*len(r),
                    constraints=[dict(type='eq',fun=lambda m:m.sum()-1,jac=lambda m:np.ones_like(m))],
                    options={'ftol':1e-12,'maxiter':400})
    weights=np.rint(result.x*10**7).astype(int)
    mass=[F(int(w),int(weights.sum())) for w in weights if w]
    rad=[F(41,40)**i for i,w in enumerate(weights) if w]
    den=sum(m*t**3 for m,t in zip(mass,rad))
    num=sum(m*n*(t**4+u**4)/(2*max(t,u)) for m,t in zip(mass,rad) for n,u in zip(mass,rad))
    q=num/den
    upper=F(-((-q.numerator*10**7)//q.denominator),10**7)
    assert q<=upper<F(943,1000)
    Path('radial_upper.json').write_text(json.dumps({'s':4,'radius_ratio':'41/40','mass_counts':weights.tolist(),
        'upper_rational':str(upper),'quotient_approx':float(q)},indent=2)+'\n')
    print('rational upper enclosure',upper,float(upper))

if __name__=='__main__': run()
