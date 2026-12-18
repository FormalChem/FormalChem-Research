"""Same-exponent search. Reuse the checked FourChannel path format.
Floating LP and dual prices propose atoms; only the integer path replay
is used to publish a candidate kappa. Nothing here emits or builds Lean.
"""
import os
for var in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[var]='1'
from pathlib import Path
import json
from fractions import Fraction as F
import sys
import warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.signal import find_peaks
from importlib.util import spec_from_file_location, module_from_spec

HERE=Path(__file__).resolve().parent
STAGE4=HERE.parent/'stage4_s460_dict_probe'
sys.path.insert(0,str(STAGE4))
from search import angular_minimum, basis, dictionary
spec=spec_from_file_location('offline_wave',STAGE4/'wave.py')
wave=module_from_spec(spec)
spec.loader.exec_module(wave)

from functools import cache

@cache
def valid_rotation(r,f):
    try:
        wave.rotations(F(69,20)+F(str(r)),F(str(f)))
        return True
    except ValueError:
        return False

def search():
    s=4.45
    u=np.linspace(0,3,8193)
    K=basis(s,4,u,[(0,'cos',0)])[0]
    ui,t=np.meshgrid(np.unique(np.r_[np.arange(0,1030,24),np.arange(1030,4100,80),6144,8192]),
                     np.linspace(-1,1,7))
    ui,t=ui.ravel(),t.ravel()
    terms=[t for t in dictionary(s)[2] if valid_rotation(*t[1:])]
    # Penalize rotation curvature using exactly the two rate classes
    # in Universal/FourChannelArith and the smallest grid increment.
    delta=3/8192
    factor=(delta**2/8)*2/(1+np.exp(-2*(s-1)*u))
    fast=factor*np.exp(-3.45*np.maximum(0,u-delta))
    slow=factor*np.exp(-2*np.maximum(0,u-delta))
    fixed=2*slow+.5*fast*sum(r*r for r in (2*s,2*s+2,4,2*s+4,6,2*s+6))
    kcost=2*(s-1)**2
    best=(-1,None)
    for it in range(46):
        ch,r,f=np.array(terms).T
        ch=ch.astype(int)
        leg=np.polynomial.legendre.legvander(t,3)
        cost=(r+f+s-1)**2
        def atoms(x):
            return np.exp(-x*r)*np.cos(x*f)/np.cosh((s-1)*x)
        A=atoms(u[ui,None])*leg[:,ch]+cost*fast[ui,None]
        b=(K[ui]*leg).sum(axis=1)-fixed[ui]
        A=np.column_stack((A,1+kcost*fast[ui]))
        with warnings.catch_warnings():
            warnings.simplefilter('ignore',OptimizeWarning)
            for method in ('highs-ipm','highs-ds'):
                sol=linprog([0.]*len(terms)+[-1.],A_ub=A,b_ub=b,method=method,
                            options=dict(primal_feasibility_tolerance=1e-8,threads=1,
                                         dual_feasibility_tolerance=1e-8,presolve=False))
                if sol.success: break
            else: raise ArithmeticError(sol.message)
        w=sol.x[:-1]
        res=K.copy()
        for l in range(4):
            mask=(ch==l)&(w>1e-10)
            res[:,l]-=(np.exp(-u[:,None]*r[mask])*np.cos(u[:,None]*f[mask]))@w[mask]/np.cosh((s-1)*u)
        val,theta=angular_minimum(res)
        fit=(val-fixed-fast*(cost@w))/(1+kcost*fast)
        minima=np.r_[0,find_peaks(-fit)[0],len(u)-1]
        bad=minima[fit[minima]<sol.x[-1]-1e-7]
        # The dual cosine transform chooses frequencies missing in the current LP.
        dual=-sol.ineqlin.marginals
        d=dual>1e-11
        freq=np.arange(0,180.01,.05)
        y=np.cos(u[ui[d],None]*freq).T@((dual[d]/np.cosh((s-1)*u[ui[d]]))[:,None]*leg[d])
        y+=((freq+s-1)**2*(fast[ui]@dual))[:,None]
        extra=[]
        for l in range(4):
            idx=find_peaks(-y[:,l])[0]
            extra.extend((l,0.,round(float(freq[j]),2)) for j in idx if y[j,l]<-2e-7 and valid_rotation(0,round(float(freq[j]),2)))
        print(it,len(terms),len(ui),round(sol.x[-1],9),round(fit.min(),9),len(bad),len(extra),flush=True)
        if fit.min()>best[0]:
            best=(float(fit.min()),[[l,str(r0),str(f0),f'{v:.10f}']
                  for (l,r0,f0),v in zip(terms,w) if v>1e-9])
        if not len(bad) and not extra: break
        if it in (15, 24, 32, 39):
            terms=sorted(set([a for a,v,rc in zip(terms,w,sol.lower.marginals)
                              if v>1e-10 or rc<8e-5]+extra))
        keep=(sol.slack<0.00065)|(ui==0)|(ui==8192)
        ui,t=np.r_[ui[keep],bad],np.r_[t[keep],theta[bad]]
    return best

def replay(score,terms):
    fail=[]
    for j in range(int(score*10**6)-5,948070,-5):
        k=F(j,10**6)
        c=wave.path(F(89,20),k,terms)
        if c['pass_wave']:
            for finer in range(j+4,j,-1):
                try_k=F(finer,10**6)
                fine=wave.path(F(89,20),try_k,terms)
                if fine['pass_wave']:
                    c=fine
                    break
                fail.append(dict(k=str(try_k),**fine))
            return dict(s='89/20',candidate=c,rounded_terms=terms,format=['l','decay','frequency','coefficient'],
                        floating_penalized_minimum=score,failed_higher=fail)
        fail.append(dict(k=str(k),**c))
    raise ArithmeticError('no improvement')

if __name__=='__main__':
    score,terms=search()
    obj=replay(score,terms)
    print('checked',obj['candidate']['kappa'],obj['candidate']['steps'],flush=True)
    print(json.dumps(obj))
