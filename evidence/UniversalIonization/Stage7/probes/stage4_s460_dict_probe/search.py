"""Exchange LP with nonnegative exp(-r*u)*cos(f*u) atoms in four Legendre channels."""
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"
import json
from pathlib import Path
import sys
import time
import warnings

import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.signal import find_peaks

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "universal_break_1052"))
from channel_bounds import basis, OLD

POWERS = ("4.55", "4.60", "4.65")


def dictionary(s):
    seed = min(sorted(OLD.glob("candidate_*_extended.json")),
               key=lambda f: abs(float(f.name.split("_")[1])-s))
    terms = {(l, v if t == "exp" else 0., v if t == "cos" else 0.)
             for l, t, arg, _ in json.loads(seed.read_text())["terms"] for v in [float(arg)]}
    for l in range(4):
        terms.update((l, 0., float(f)) for f in [*range(0, 47, 2), *range(48, 101, 5)])
        if l:
            terms.update((l, round(r, 6), 0.) for r in
                         [abs(s-1-2*l), s+1+2*l, 1., 3., 6., 12., 24.])
    original = len(terms)
    for l in range(4):
        terms.update((l, 0., float(f)) for f in [*range(1, 36, 2), *range(48, 161, 4)])
        terms.update((l, r, float(f)) for r in (0.5, 2., 8.)
                     for f in (2, 4, 6, 8, 12, 16, 24, 36, 52, 76, 100))
        terms.update((l, r, 0.) for r in (.125, .25, .5, 1.5, 2., 4., 8., 16., 32., 64.))
    return seed.name, original, sorted(terms)


def angular_minimum(residual):
    # The only interior minimum of this cubic has nonnegative second derivative.
    a, b, c, d = residual.T
    left, right = a-b+c-d, a+b+c+d
    angle = np.where(left < right, -1., 1.)
    low = np.minimum(left, right)
    lin, con = 3*c, b-1.5*d
    disc = lin*lin-30*d*con
    root = np.sqrt(np.maximum(0, disc))
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.where(lin >= 0, -2*con/(lin+root), (root-lin)/(15*d))
    t = np.where((disc >= 0) & (np.abs(t) <= 1), t, angle)
    val = a+t*b+(3*t*t-1)*c/2+(5*t*t-3)*t*d/2
    return np.minimum(low, val), np.where(val < low, t, angle)


def exchange(power, terms, margin=False, initial=None):
    s = float(power)
    grid = np.linspace(0, 3, 8193)
    channels = np.array([l for l, r, f in terms])
    rates = np.array([r for l, r, f in terms])
    kernels, atoms = basis(s, 4, grid, [(l, "cos", f) for l, r, f in terms])
    atoms *= np.exp(-grid[:,None]*rates)
    groups = [np.flatnonzero(channels == l) for l in range(4)]
    if initial is None:
        ui, theta = np.meshgrid(np.unique(np.r_[np.arange(0, 1024, 27),
                                                np.arange(1024, 4096, 95), 6144, 8192]),
                                np.linspace(-1, 1, 7))
        ui, theta = ui.ravel(), theta.ravel()
    else:
        ui, theta = initial
    # Optional LP penalty anticipates the minimum-width interpolation loss.
    # On the shifted residual, the kappa coefficient is (1+exp(-2*(s-1)*u))/2.
    x = np.maximum(grid-3/8192, 0)
    factor = (3/8192)**2/8 * 2/(1+np.exp(-2*(s-1)*grid)) if margin else np.zeros_like(x)
    slow, fast = factor*np.exp(-2*x), factor*np.exp(-3.45*x)
    cost = np.array([(s-1+r+f)**2 for l, r, f in terms])
    fixed = 2*slow + .5*fast*sum(r*r for r in (2*s, 2*s+2, 4, 2*s+4, 6, 2*s+6))
    kcost = .5*(2*(s-1))**2
    started = time.monotonic()
    for it in range(48):
        leg = np.polynomial.legendre.legvander(theta, 3)
        A = np.column_stack([atoms[ui]*leg[:, channels]+fast[ui,None]*cost, 1+kcost*fast[ui]])
        b = (kernels[ui]*leg).sum(axis=1)-fixed[ui]
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", OptimizeWarning)
            for method in ("highs-ipm", "highs-ds"):
                sol = linprog([0.]*len(terms)+[-1.], A_ub=A, b_ub=b, method=method,
                              options=dict(primal_feasibility_tolerance=1e-8,
                                           dual_feasibility_tolerance=1e-8, threads=1,
                                           parallel=False, presolve=False))
                if sol.success:
                    break
            else:
                raise ArithmeticError(sol.message)
        weights, objective = sol.x[:-1], sol.x[-1]
        residual = kernels.copy()
        for l, g in enumerate(groups):
            residual[:,l] -= atoms[:,g] @ weights[g]
        low, angles = angular_minimum(residual)
        penalized = (low-fixed-fast*(cost@weights))/(1+kcost*fast)
        idx = np.r_[0, find_peaks(-penalized)[0], len(grid)-1]
        bad = idx[penalized[idx] < objective-3e-7]
        if it%5 == 0 or not len(bad):
            print(power, it, len(ui), len(terms), objective, low.min(), len(bad),
                  round(time.monotonic()-started, 2), flush=True)
        if not len(bad) or it == 47:
            break
        # Keep nearly active constraints and add the missing minima.
        keep = (sol.slack < 1e-3) | (ui == 0) | (ui == 8192)
        ui, theta = np.r_[ui[keep], bad], np.r_[theta[keep], angles[bad]]
    data = dict(s=power, channels=4, dictionary_size=len(terms), wave_margin_lp=margin,
                iterations=it+1, rows=len(ui), missing_minima=len(bad),
                objective=float(objective), sampled_minimum=float(low.min()),
                penalized_minimum=float(penalized.min()), wall_s=time.monotonic()-started,
                terms=[[l,str(r),str(f),f"{w:.10f}"] for (l,r,f), w in zip(terms, weights)
                       if w > 1e-9])
    return data, (ui, theta)


def run(power):
    seed, n, terms = dictionary(float(power))
    data, points = exchange(power, terms)
    data.update(seed=seed, original_dictionary_size=n)
    dest = HERE / f"lp_{power}.json"
    dest.write_text(json.dumps([data], indent=1)+"\n")
    adjusted, _ = exchange(power, terms, True, points)
    dest.write_text(json.dumps([data, adjusted], indent=1)+"\n")


if __name__ == "__main__":
    for power in sys.argv[1:] or POWERS:
        run(power)
