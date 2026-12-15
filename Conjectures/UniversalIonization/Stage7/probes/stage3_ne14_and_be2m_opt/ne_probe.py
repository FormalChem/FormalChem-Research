"""Audit prerequisites for the existing one-moment empty-core certificate."""

import json
import resource
import sys
import time
import warnings
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from scipy.optimize import OptimizeWarning, linprog

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "be_dianion_breakthrough"))
from geometry import certify, dictionary
from low_z import pair_sum_upper
from one_moment import PinnedAtom, cross_certificate, gamma, sqrt_floor


def legendre_values(t, degree):
    values = [Q(1), t]
    for k in range(1, degree):
        values.append(((2*k + 1)*t*values[k] - k*values[k - 1]) / (k + 1))
    return values


def geometry_dual():
    # All upstream polynomial dictionaries embed in this one, with u=sqrt(x).
    terms = [(k, ell) for k in range(1, 17) for ell in range(9)]
    u, w = np.meshgrid(np.linspace(0, 1, 81), np.linspace(0, 1, 81))
    keep = (u < 1) | (w < 1)
    u, w = u[keep], w[keep]
    rhs = (1 - u*u/2) / np.sqrt(1 - u*u*w)
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Unrecognized options detected.*", category=OptimizeWarning)
        result = linprog(rhs, A_ub=-dictionary(u, w, terms).T,
                         b_ub=np.full(len(terms), 0.99999),
                         A_eq=np.ones((1, len(u))), b_eq=[12], method="highs",
                         options={"threads": 1})
    if not result.success:
        raise ArithmeticError(result.message)
    support = [(Q(round(80*u[i]), 80), Q(round(80*w[i]), 80),
                Q(round(result.x[i]*10**10), 10**10))
               for i in np.flatnonzero(result.x > 1e-9)]
    x, y, last = support[-1]
    support[-1] = x, y, last + 12 - sum(row[2] for row in support)
    assert all(weight > 0 for _, _, weight in support)
    moments = [legendre_values(2*w - 1, 8) for _, w, _ in support]
    weakest = min(sum(weight*u**k*p[ell] for (u, _, weight), p in zip(support, moments))
                  for k, ell in terms)
    assert weakest >= -1
    bound = sum(weight * (1 - u*u/2) / sqrt_floor(1 - u*u*w, 10**12)
                for u, w, weight in support)
    simple_upper = Q(89961, 10000)
    assert bound < simple_upper < 9
    # A coefficient c_(k,ell)>=0 contributes -c_(k,ell) to gamma.
    # The exact moment inequalities and pointwise minorant then bound gamma.
    return dict(radial_powers_of_sqrt_radius_ratio=[1, 16], angular_degrees=[0, 8],
                support_u_w_weight=[[str(x) for x in row] for row in support],
                minimum_moment=str(weakest), gamma13_upper=str(bound),
                gamma13_relaxed_upper=str(simple_upper),
                outer_slope_relaxed_upper=str(simple_upper-9),
                gamma13_upper_float=float(bound), outer_slope_upper=str(bound-9),
                outer_slope_upper_float=float(bound-9))


def probe_atom(z, n, spherical):
    atom = PinnedAtom(z, n)
    sphere_row = spherical[str(n-1)]
    sphere_gamma_upper = Q(sphere_row["two_w_over_n_upper_ceiling"])
    points = [[Q(x) for x in point] for point in sphere_row["points"]]
    assert 2*pair_sum_upper(points)/(n-1) <= sphere_gamma_upper
    sphere_slope = 1 + sphere_gamma_upper - z
    assert atom.delta <= 0
    return dict(Z=z, N=n, status="failed", unmodified_geometry_slope=str(gamma(n-1)+1-z),
                pinned_outer_slope=str(atom.delta), pinned_dipole=str(atom.dipole),
                spherical_witness_outer_slope_upper=str(sphere_slope),
                spherical_escape_obstruction=sphere_slope < 0,
                parameter_search="not_run: positive pinned outer slope required",
                exact_sturm="not_run: no admissible candidate", exact_margin=None)


def main():
    start = time.monotonic()
    upstream = HERE.parent / "be_dianion_breakthrough"
    spherical = json.loads((upstream/"low_z.json").read_text())["spherical_escape"]
    data = dict(cross_bernstein_leaves=cross_certificate(), other_atoms=[])
    for z, n in ((6, 9), (7, 10), (8, 11), (10, 14)):
        row = probe_atom(z, n, spherical)
        print(z, n, row["pinned_outer_slope"], row["spherical_witness_outer_slope_upper"], flush=True)
        if z == 10:
            data["neon"] = row
        else:
            data["other_atoms"].append(row)
    extended = json.loads((upstream/"geometry_extended.json").read_text())["13"]
    proof = certify({(k, ell): c for k, ell, c in extended["coefficients"]}, half_powers=True)
    assert proof
    data["neon"]["extended_gamma13"] = str(Q(extended["gamma_numerator"], extended["denominator"]))
    data["neon"]["extended_geometry_bernstein"] = proof
    data["neon"]["polynomial_dual"] = geometry_dual()
    print("Ne gamma13 exact dual upper", data["neon"]["polynomial_dual"]["gamma13_upper_float"], flush=True)
    data.update(seconds=time.monotonic()-start, peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    (HERE/"ne14_one_moment.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
