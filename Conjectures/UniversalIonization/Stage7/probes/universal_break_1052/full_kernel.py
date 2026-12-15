"""Untruncated Coulomb kernel search. Positive higher-mode tails may be discarded in part."""
from channel_bounds import HERE, OLD, basis
from fractions import Fraction as F
import numpy as np
from scipy.signal import find_peaks
from scipy.optimize import linprog
import json, sys

def search(power,n):
    s=float(power)
    old=min(OLD.glob('candidate_*_extended.json'),key=lambda f:abs(float(f.name.split('_')[1])-s))
    terms={(l,k,float(v)) for l,k,v,w in json.loads(old.read_text())['terms']}
    for l in range(n):
        terms.update((l,'cos',float(v)) for v in [0,2,5,8,11,14,17,20,24,30,36,44,52,60,74,100])
        if l: terms.update((l,'exp',v) for v in [abs(s-1-2*l),s+1+2*l,3.,7.,16.,32.])
    terms=sorted(terms)
    ch=[l for l,_,_ in terms]
    uf=np.linspace(0,3,2201)
    tf=np.unique(np.r_[np.linspace(-1,1,121),1-10.**np.linspace(-7,-1,26)])
    angular=np.polynomial.legendre.legvander(tf,n-1)
    k,f=basis(s,n,uf,terms)
    truncated=k@angular.T
    x=np.exp(-2*uf[:,None])
    full=k[:,:1]/np.sqrt(np.maximum(1e-12,(1-x)**2+2*x*(1-tf)))
    tail=full-truncated
    us,ts=np.meshgrid(np.arange(0,len(uf),65),np.arange(0,len(tf),12))
    ui,ti=us.ravel(),ts.ravel()
    for it in range(50):
        mat=np.column_stack((f[ui]*angular[ti][:,ch],-tail[ui,ti],np.ones(len(ui))))
        res=linprog([0.]*(len(terms)+1)+[-1.],A_ub=mat,b_ub=truncated[ui,ti],
                    bounds=[(0,None)]*len(terms)+[(0,1),(0,1)],
                    options=dict(primal_feasibility_tolerance=1e-8,dual_feasibility_tolerance=1e-8))
        if not res.success:
            res=linprog([0.]*(len(terms)+1)+[-1.],A_ub=mat,b_ub=truncated[ui,ti],
                        bounds=[(0,None)]*len(terms)+[(0,1),(0,1)],method='highs-ipm',options={'presolve':False})
        if not res.success: raise ArithmeticError(res.message)
        weight,alpha=res.x[:-2],res.x[-2]
        radial=k.copy()
        for l in range(n):
            sel=np.array(ch)==l
            radial[:,l]-=f[:,sel]@weight[sel]
        val=radial@angular.T+alpha*tail
        low=val.min(axis=1); theta=val.argmin(axis=1)
        idx=np.r_[0,find_peaks(-low)[0],len(uf)-1]
        bad=idx[low[idx]<res.x[-1]-2e-7]
        if not len(bad):break
        ui,ti=np.r_[ui,bad],np.r_[ti,theta[bad]]
    obj=dict(s=power,channels=n,retained_tail=f'{alpha:.10f}',sample_only=f'{min(low):.9f}',
             terms=[[l,k,str(v),f'{w:.10f}'] for (l,k,v),w in zip(terms,weight) if w>1e-9])
    print(s,n,alpha,min(low),flush=True)
    (HERE/f'full_candidate_{n}_{power}.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
if __name__=='__main__':
    for power in sys.argv[2:]: search(power,int(sys.argv[1]))
