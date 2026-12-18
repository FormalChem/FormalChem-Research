"""Direct maximization of fitted rank-one bathtub prices in finite density families."""
from pathlib import Path
import json
import numpy as np
from scipy.optimize import differential_evolution
from bathtub import Grid,radial_fit,SLATER
OUT=Path(__file__).resolve().parent
def main():
    grid=Grid(7)
    obj=lambda p:-grid.evaluate(p,True)['optimized_basis']
    g=differential_evolution(obj,[(.3,3.3),(.6,10),(-1.3,1.3),(.6,10),(-.7,.7),(-.7,.7)],
                             seed=3863,popsize=3,maxiter=4,polish=False,workers=1,tol=0)
    res={'three_d':{'parameters':g.x.tolist(),'evaluations':g.nfev,'optimized_coarse':-g.fun,
                    'refit':{n:Grid(n).evaluate(g.x,True) for n in (11,14)}}}
    print('three_d',res,flush=True)
    f=lambda p:-radial_fit(24,'custom',p,True)['optimized']
    r=differential_evolution(f,[(.15,4.5)]+[(-1.4,1.4)]*4,seed=1731,popsize=3,maxiter=5,polish=False,workers=1,tol=0)
    res['radial']={'parameters':r.x.tolist(),'evaluations':r.nfev,'optimized_coarse':-r.fun,
                   'refit':{n:radial_fit(n,'custom',r.x) for n in (64,144)}}
    res['nonradial_finite_perturbation_lower']=SLATER*(1-1/24+1/(40*12**3))/1.01**(4/3)
    print('radial',res['radial'],flush=True)
    (OUT/'nested.json').write_text(json.dumps(res,indent=2)+'\n')
if __name__=='__main__': main()
