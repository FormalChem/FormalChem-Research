"""Numerical Be residual and direct inner projection on the Dirichlet ball."""

import json
import resource
import sys
import time
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.linalg import eigh, eigh_tridiagonal
from scipy.optimize import minimize
from scipy.special import roots_laguerre, sph_harm_y

HERE = Path(__file__).resolve().parent
for upstream in ("stage3_be2m_screened_bf", "newtool_feshbach_be2m"):
    sys.path.insert(0, str(HERE.parent / upstream))
from orbitals import ci_matrix
from probe_screened_bf import (
    N, R, X, Z, GL_WEIGHT, field, fill, self_numeric, solve_field,
)

BASELINE = (1.6, ((5.547, 1.671),))
INHERITED = -10451 / 600
REFERENCE = -14.667356
PAIR = np.triu_indices(N, 1)
LAGUERRE, LAGUERRE_WEIGHT = roots_laguerre(12)
OCTAHEDRON = np.vstack((np.eye(3), -np.eye(3)))


def numerical_minimum(a, shells):
    constant = self_numeric(shells) + 3*N/(5*a)
    t = (X + 1)*a/2
    weights = 3*(X + 1)**2*GL_WEIGHT/8

    def value_grad(parameters):
        r, theta, phi = parameters.reshape(3, N)
        sin_t, cos_t = np.sin(theta), np.cos(theta)
        sin_p, cos_p = np.sin(phi), np.cos(phi)
        direction = np.array([sin_t*cos_p, sin_t*sin_p, cos_t]).T
        points = r[:, None]*direction
        diff = points[PAIR[0]] - points[PAIR[1]]
        distance = np.maximum(np.linalg.norm(diff, axis=1), 1e-12)
        w = w_prime = np.zeros(N)
        for q, b in shells:
            plus, minus = np.hypot(b, r[:, None]+t), np.hypot(b, r[:, None]-t)
            w = w + 2*q/(plus+minus) @ weights
            w_prime = w_prime - (
                2*q*((r[:, None]+t)/plus+(r[:, None]-t)/minus)/(plus+minus)**2
            ) @ weights
        g = np.zeros((N, 3))
        np.add.at(g, PAIR[0], -diff/distance[:, None]**3)
        np.add.at(g, PAIR[1], diff/distance[:, None]**3)
        d_theta = r[:, None]*np.array([cos_t*cos_p, cos_t*sin_p, -sin_t]).T
        d_phi = (r*sin_t)[:, None]*np.array([-sin_p, cos_p, np.zeros(N)]).T
        gradient = np.concatenate(((g*direction).sum(axis=1) - w_prime,
                                   (g*d_theta).sum(axis=1), (g*d_phi).sum(axis=1)))
        return constant - w.sum() + (1/distance).sum(), gradient

    def encode(points):
        r = np.linalg.norm(points, axis=1)
        return np.concatenate((r, np.arccos(points[:, 2]/r), np.arctan2(points[:, 1], points[:, 0])))

    bounds = [(0, R)]*N + [(0, np.pi)]*N + [(None, None)]*N
    rng = np.random.default_rng(20261213)
    starts = [encode(radius*OCTAHEDRON) for radius in (1., 2., 5., 12.)]
    groups = ["octahedron"]*len(starts)
    for label, low, high in (("interior", .25, 4.), ("whole_ball", .25, 12.), ("near_boundary", 10., 12.)):
        for _ in range(20):
            direction = rng.normal(size=(N, 3))
            radii = rng.uniform(low, high, (N, 1))
            starts.append(encode(radii*direction/np.linalg.norm(direction, axis=1, keepdims=True)))
            groups.append(label)
    trials = [minimize(value_grad, start, jac=True, method="L-BFGS-B", bounds=bounds,
                       options=dict(maxiter=600, ftol=2e-14, gtol=2e-8))
              for start in starts]
    best = min(trials, key=lambda res: res.fun)
    boundary = value_grad(encode(R*OCTAHEDRON))[0]
    outside_floor = constant - N*field(10, a, shells) + len(PAIR[0])/(2*R)
    return dict(optimum_estimate_Ha=float(best.fun), radii=best.x[:N].tolist(),
                spherical_coordinates=best.x.reshape(3, N).tolist(),
                unprojected_gradient_norm=float(np.linalg.norm(best.jac)),
                status="numerical_multistart",
                starts=[dict(group=g, energy_Ha=float(res.fun), converged=bool(res.success))
                        for g, res in zip(groups, trials)],
                boundary_octahedron_Ha=float(boundary),
                all_radii_at_least_10_floor_estimate_Ha=float(outside_floor),
                origin_of_shell_floor="C - 6*W(10) + 15/24 by monotonic W and each pair distance <=24")


def shell_background(z_core, z_valence):
    x, w = LAGUERRE, LAGUERRE_WEIGHT
    # Hydrogenic u^2 dr for 1s, 2s and 2p, with two electrons per subshell.
    masses = np.concatenate((w*x*x, w*x*x*(2-x)**2/4, w*x**4/12))
    radii = np.concatenate((x/(2*z_core), x/z_valence, x/z_valence))
    return radii, masses


def shell_field(r, a, shells):
    s, mass = map(np.asarray, shells)
    r = np.asarray(r)[..., None]

    def primitive(t):
        return np.where(t < a, t*t*(3/(4*a) - t*t/(8*a**3)), t-3*a/8)

    return ((primitive(r+s) - primitive(abs(r-s)))/(2*r*s)) @ mass


def shell_self(shells):
    s, mass = map(np.asarray, shells)
    return float(np.sum(mass[:, None]*mass / np.maximum(s[:, None], s))/2)


def radial(a, shells, model, size, vectors=False):
    if model == "plummer":
        levels = solve_field(a, shells, size, max_ell=3, levels=4, vectors=vectors)
        return levels, self_numeric(shells) + 3*N/(5*a)

    h = R/(size+1)
    r = h*np.arange(1, size+1)
    common = 1/h**2 - Z/r + shell_field(r, a, shells)
    off = np.full(size-1, -1/(2*h*h))
    levels = [eigh_tridiagonal(common + ell*(ell+1)/(2*r*r), off,
                              select="i", select_range=(0, 3), eigvals_only=not vectors)
              for ell in range(4)]
    return levels, shell_self(shells) + 3*N/(5*a)


def fit_backgrounds():
    def free(x):
        return x[0], ((x[1], x[2]),)

    def neutral(x):
        return x[0], ((6., x[1]),)

    def occupied_profile(x):
        return x[0], shell_background(x[1], x[2])

    def fixed_core_profile(x):
        return x[0], shell_background(3.7, x[1])

    settings = [
        ("plummer_charge_below_6", "plummer", free, [(0.6, 4.0), (3., 5.999), (.35, 4.)],
         [(1.6, 5.55, 1.67), (2.5, 5.9, 2.), (1., 5., 1.3)]),
        ("plummer_charge_6", "plummer", neutral, [(0.6, 4.), (.35, 4.)],
         [(1.6, 1.67), (2.5, 2.), (1., 1.3)]),
        ("occupation_shell_profile_charge_6", "occupied_profile", occupied_profile,
         [(.6, 4.), (.6, 5.), (.35, 2.)], [(1.6, 3.7, .9), (2., 2.2, 1.2), (1.3, 4., .6)]),
        ("occupation_shell_profile_fixed_core_charge_6", "occupied_profile", fixed_core_profile,
         [(.6, 4.), (.35, 2.)], [(1.6, .9), (2., 1.2)]),
    ]
    fits = [("prior_plummer", "plummer", *BASELINE, [])]
    for label, model, decode, bounds, starts in settings:
        def objective(x):
            a, shells = decode(x)
            levels, constant = radial(a, shells, model, 1100)
            return constant - fill(levels, N)[0]

        trials = [minimize(objective, start, method="Powell", bounds=bounds,
                           options=dict(maxiter=38, xtol=3e-4, ftol=2e-8))
                  for start in starts]
        winner = min(trials, key=lambda res: res.fun)
        # Decimal parameters make results reproducible and Plummer data rational.
        a, shells = decode(np.round(winner.x, 4))
        metadata = [dict(parameters=res.x.tolist(), screened_base_Ha=-float(res.fun),
                         converged=bool(res.success), evaluations=int(res.nfev))
                    for res in trials]
        fits.append((label, model, a, shells, metadata))
        print("fit", label, a, winner.x, -winner.fun, flush=True)
    return fits


def sector(determinant):
    return (sum(row[3] for row in determinant),
            sum(1-2*row[4] for row in determinant),
            sum(row[1] for row in determinant) % 2)


def symmetry_witnesses(levels, constant):
    orbitals = [(float(energy), ell, j, m, spin)
                for ell, channel in enumerate(levels) for j, energy in enumerate(channel)
                if (ell == 0 and j <= 2) or (0 < ell and j < 2)
                for m in range(-ell, ell+1) for spin in range(2)]
    core = tuple(orbital for orbital in orbitals if orbital[1:3] == (0, 0))
    test = [orbital for orbital in orbitals if orbital[1] <= 1]
    test_valence = [orbital for orbital in test if orbital[1:3] != (0, 0)]
    full_sectors = {sector(det) for det in combinations(test, N)}
    frozen_sectors = {sector(det) for det in combinations(test_valence, N-2)}
    # Sign symmetry permits the lowest det to be sought among M_L>=0, M_S>=0.
    # One radial d shell plus one f shell suffice as trial orbitals.
    trial_valence = [orbital for orbital in orbitals if orbital[1:3] != (0, 0)
                     and (orbital[1] <= 1 or orbital[2] == 0)]
    best = {"full_sp": (float("inf"), None), "paired_core_sp": (float("inf"), None)}
    for det in combinations(trial_valence, N-2):
        signature = sector(det)
        if signature[0] < 0 or signature[1] < 0 or signature in frozen_sectors:
            continue
        energy = sum(row[0] for row in det)
        if energy < best["paired_core_sp"][0]:
            best["paired_core_sp"] = energy, det
        if signature not in full_sectors and energy < best["full_sp"][0]:
            best["full_sp"] = energy, det
    return {key: dict(upper_estimate_Ha=float(sum(row[0] for row in core) + energy - constant),
                      valence=occupation, sector=sector(occupation))
            for key, (energy, occupation) in best.items()}


def direct_projection_ritz(a, shells, model, size):
    levels, constant = radial(a, shells, model, size, vectors=True)
    # Fourth s radial state is in the Ritz space and outside the projector.
    specs = [(0, j) for j in range(4)] + [(1, j) for j in range(2)]
    radial_u = np.column_stack([levels[ell][1][:, j] for ell, j in specs])
    one = np.array([levels[ell][0][j] for ell, j in specs])
    r = R*np.arange(1, size+1)/(size+1)
    w = field(r, a, shells) if model == "plummer" else shell_field(r, a, shells)
    w_matrix = radial_u.T @ (w[:, None]*radial_u)
    radial_indices, angular, magnetic = np.array(
        [(i, ell, m) for i, (ell, _) in enumerate(specs) for m in range(-ell, ell+1)]
    ).T
    n_spatial = len(angular)
    eri = np.zeros((n_spatial,)*4)
    x, weights = np.polynomial.legendre.leggauss(8)
    theta = np.arccos(x)
    y = np.array([sph_harm_y(ell, m, theta, 0).real for ell, m in zip(angular, magnetic)])
    delta_m = magnetic[:, None]-magnetic
    products = (radial_u[:, None, :]*radial_u[:, :, None]).reshape(size, -1)
    for k in range(3):
        inner = np.cumsum(r[:, None]**k*products, axis=0) / r[:, None]**(k+1)
        reversed_source = (products/r[:, None]**(k+1))[::-1]
        outer = np.vstack((np.cumsum(reversed_source, axis=0)[-2::-1], np.zeros((1, products.shape[1]))))
        radial_eri = (products.T @ (inner + r[:, None]**k*outer)).reshape((len(specs),)*4)
        coeff = np.zeros((n_spatial, n_spatial))
        for m in range(-k, k+1):
            op = sph_harm_y(k, m, theta, 0).real*np.sqrt(4*np.pi/(2*k+1))
            moment = 2*np.pi*(y*(weights*op)) @ y.T
            mask = (delta_m == m) & ((angular[:, None]+angular+k) % 2 == 0) & (angular[:, None]+angular >= k)
            coeff += np.where(mask, moment, 0.)
        angular_eri = coeff[:, :, None, None]*coeff[None, None, :, :]
        angular_eri *= (1-2*(delta_m % 2))[:, :, None, None]
        angular_eri *= delta_m[:, :, None, None] == -delta_m[None, None, :, :]
        eri += radial_eri[np.ix_(radial_indices, radial_indices, radial_indices, radial_indices)]*angular_eri
    eri[np.abs(eri) < 1e-13] = 0
    one_res = -w_matrix[np.ix_(radial_indices, radial_indices)]
    one_res *= (angular[:, None] == angular) & (delta_m == 0)
    residual, dets = ci_matrix(one_res, eri, N, magnetic)
    closed_core = np.array([det & 3 == 3 for det in dets])
    dets = [det for det, keep in zip(dets, closed_core) if keep]
    residual = residual[closed_core][:, closed_core].toarray()
    residual.flat[::len(dets)+1] += constant
    test = np.array([not det & (3 << 6) for det in dets])
    gram = residual[np.ix_(test, test)]
    moments = residual[:, test]
    correction = moments @ np.linalg.solve(gram, moments.T)
    correction = (correction + correction.T)/2
    screened = np.array([sum(one[radial_indices[p//2]] for p in range(2*n_spatial) if det & (1 << p))
                         - constant for det in dets])
    projected = correction + np.diag(screened)
    projected_ground = eigh(projected, subset_by_index=[0, 0], eigvals_only=True)[0]
    test_block_ground = eigh(projected[np.ix_(test, test)], subset_by_index=[0, 0], eigvals_only=True)[0]
    return dict(radial_grid=size, test_rank_in_sector=int(test.sum()), trial_dimension=len(dets),
                sector="paired 1s core, M_L=M_S=0", one_extra_radial_trial_orbital="4s",
                gram_min_eigenvalue=float(eigh(gram, subset_by_index=[0, 0], eigvals_only=True)[0]),
                direct_BF_Ritz_Ha=float(projected_ground),
                direct_BF_Ritz_on_test_span_Ha=float(test_block_ground),
                screened_Ritz_Ha=float(screened.min()),
                interpretation="Numerical restricted Rayleigh-Ritz estimate for this frozen-core direct projection")


def main():
    start = time.monotonic()
    residual = numerical_minimum(*BASELINE)
    print("residual min and shell", residual["optimum_estimate_Ha"], residual["boundary_octahedron_Ha"], flush=True)
    out = HERE/"be2m_results.json"
    rows = []
    for label, model, a, shells, trials in fit_backgrounds():
        computed = []
        for grid in (2200, 6000):
            levels, constant = radial(a, shells, model, grid)
            base = float(fill(levels, N)[0] - constant)
            computed.append(dict(grid=grid, screened_base_Ha=base, self_constant_Ha=constant,
                                 excluded_sectors=symmetry_witnesses(levels, constant)))
        trial = direct_projection_ritz(a, shells, model, 2400)
        witness = computed[-1]["excluded_sectors"]["full_sp"]["upper_estimate_Ha"]
        row = dict(label=label, model=model, a=float(a), parameters=np.asarray(shells).tolist(),
                   optimization=trials, finite_difference=computed, direct_BF_sector=trial,
                   symmetry_ceiling_minus_inherited_Ha=witness-INHERITED,
                   symmetry_ceiling_minus_neutral_reference_Ha=witness-REFERENCE)
        rows.append(row)
        print(label, "base", base, "ceiling", witness, "direct Ritz", trial["direct_BF_Ritz_Ha"], flush=True)
        out.write_text(json.dumps(dict(residual=residual, backgrounds=rows,
                                       seconds=time.monotonic()-start,
                                       peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),
                                  indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
