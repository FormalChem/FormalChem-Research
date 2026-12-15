"""Adversarial searches. The global fixed-N result is independent of these grids."""
import numpy as np
from scipy.optimize import minimize_scalar
from scipy.stats import qmc
from spectral import run_axis
from cartesian import triangle


def equal_pairs():
    grid = (64,44,36)
    def score(d):
        return run_axis(d,grid,detail=False)
    rows = [score(d) for d in np.linspace(.1,2.,77)]
    peaks = [rows[0],rows[-1]]
    for a,b,c in zip(rows,rows[1:],rows[2:]):
        if a['upper']<=b['upper']>=c['upper']:
            opt = minimize_scalar(lambda x:-score(x)['upper'],bounds=(a['d'],c['d']),
                                  method='bounded',options={'xatol':2.e-7})
            peaks.append(score(opt.x))
    peak = max(peaks,key=lambda r:r['upper'])
    d = peak['d']
    opt = minimize_scalar(lambda x:-run_axis(x,(128,84,72),False)['upper'],
                          bounds=(max(.1,d-.01),min(2.,d+.01)),method='bounded',
                          options={'xatol':1.e-7})
    best = opt.x
    fine = [run_axis(best,grid,hybrid=True,eps=.15)
            for grid in [(144,96,88),(240,144,128)]]
    failed = run_axis(best,(144,96,88),hybrid=True)['hybrid']
    return dict(domain=[.1,2.],grid=grid,scan=rows,local_peaks_and_endpoints=peaks,
                refined_d=best,levels=fine,failed_fixed_floor=failed,
                conclusion='Sampled and locally refined maximum only. Negative condition margin invalidates a candidate.')


def sample_profiles(k):
    if k==2:
        bounds = [[.12,2.],[.18,.82],[.62,1.7],[-4.,5.],[-4.,5.]]
        keys = ['d','second_mass_fraction','radius2','b1','b2']
        def coarse(x):
            return run_axis(x[0],(56,72,40),False,x[1:])['lower']
        def fine(x):
            return [run_axis(x[0],g,True,x[1:]) for g in [(112,128,76),(208,212,144)]]
        power = 7
    else:
        bounds = [[.35,1.7],[-.3,1.5],[.25,1.5]]+[[.85,1.45]]*2+[[.5,1.32]]*2+[[-3.,5.]]*3
        keys = ['d','x3','y3','radius2','radius3','mass2','mass3','b1','b2','b3']
        def coarse(x):
            return triangle(24,x,False)
        def fine(x):
            return [triangle(n,x) for n in (40,64)]
        power = 6
    seed = 1711+k
    points = qmc.Sobol(d=len(keys),scramble=True,seed=seed).random_base2(power)
    pars = qmc.scale(points,*np.array(bounds).T)
    scores = np.array([coarse(p) for p in pars])
    finalists = [fine(pars[j]) for j in np.argsort(-scores)[:3]]
    best = max((r[-1] for r in finalists),key=lambda r:r['lower'])
    return dict(centers=k,keys=keys,bounds=bounds,seed=seed,power=power,coarse_lower=scores,
                levels=finalists,best_by_fine_lower=best,
                scope='Sobol screening of lower estimates, then two resolutions of the three finalists. '
                      'Each component is proportional to p(u) exp(b u^2), u=distance/radius, with total mass k. '
                      'First radius 1, second center at distance d. Third vertex (x3,y3). '
                      'Coarse triangle grid 24^3 ranks the projected trial, with discretization bias. '
                      'No claim of a maximum in this restricted box.')
