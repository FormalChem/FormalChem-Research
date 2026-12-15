"""Nested adversarial searches. Every evaluation reoptimizes the row prices."""
import numpy as np
from scipy.optimize import differential_evolution

from densities import cloud, droplets, Problem, radial


def make_case(name, params, n):
    if name == 'cloud':
        return cloud(n, params)
    if name == 'overlap':
        return droplets(n, 2, params[0])
    return Problem([radial(n, name, np.exp(params[0]), params=params[1:])])


def search(mellin, variation):
    runs = {}
    for name, seed, bounds, iterations in [
        ('log_spline', 7301, [(0., 4.8)]+[(-3., 3.)]*8, 9),
        ('lane_warp', 7302, [(0., 3.)]+[(-1.6, 1.6)]*7, 8),
        ('cloud', 7303, [(-.6, .6)]*3+[(-.38, 1.1)]*4+
         [(.05, .95), (.52, 1.25), (.6, 1.4), (1., 1.7)]+[(-1.2, 1.2)]*6, 5),
        ('overlap', 7304, [(1., 2.)], 6)]:
        n = 14 if name == 'cloud' else 24
        history = []
        def obj(p):
            problem = make_case(name, p, n)
            o = problem.solve(mellin, 64, detail=False, modes=7)
            value = o['best']
            if name in ('log_spline', 'lane_warp'):
                value = min(value, variation.radial(problem.shells[0])['with_variation'])
            history.append(dict(value=value, params=p.tolist(), joint=o['joint']['value'],
                                tangent_gap=o['joint']['residual_to_box_tangent'],
                                status=o['joint']['status']))
            return -value

        res = differential_evolution(obj, bounds, popsize=3, seed=seed, maxiter=iterations,
                                     polish=False, tol=0., workers=1)
        # Retain a distinct runner-up for a second, finer minimax selection.
        ranked = sorted(history, key=lambda z: -z['value'])
        finalists = []
        for trial in ranked:
            if all(np.linalg.norm(np.subtract(t['params'], trial['params'])) > .05 for t in finalists):
                p = trial['params']
                b = make_case(name, p, 44 if name != 'cloud' else 28)
                f = b.solve(mellin, 144, modes=12)
                score = f['best']
                if name in ('log_spline', 'lane_warp'):
                    score = min(score, variation.radial(b.shells[0])['with_variation'])
                finalists.append(dict(params=p, coarse=trial['value'], medium=score,
                                       gap=f['joint']['residual_to_box_tangent']))
            if len(finalists) >= 4:
                break
        best = max(finalists, key=lambda z: z['medium'])
        runs[name] = dict(seed=seed, bounds=bounds, generations=iterations, nfev=res.nfev,
                          nodes=n, panels=64, modes=7, coarse_max=-res.fun, finalists=finalists,
                          selected=best['params'], fit_limits=sum(h['status']!=0 for h in history),
                          max_coarse_gap=max(h['tangent_gap'] for h in history))
        print('search', name, 'evals', res.nfev, 'coarse', -res.fun, 'selected', best['medium'],
              'coarse fit limits', runs[name]['fit_limits'], flush=True)
    return runs
