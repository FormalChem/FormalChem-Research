"""Optimize a finite spectral Gram cone for the Mellin–Schur majorant.

The variables are alpha, h(u)=u*g(u), and a positive semidefinite matrix.
Only the continuum verifier establishes feasibility between the sampled constraints.
"""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog


def overlap_primitive(s, u):
    x = s * u
    # (sin(x) - x cos(x))/x^3, evaluated near zero by its power series.
    z = x * x
    regular = (np.sin(x) - x * np.cos(x)) / np.where(x == 0, 1, x**3)
    series = 1 / 3 + z * (-1 / 30 + z * (1 / 840 - z / 45360))
    return s**3 * np.where(np.abs(x) < 0.04, series, regular)


def spectral_columns(theta, u, edges, norms, pairs):
    left = edges[:-1]
    right = edges[1:]
    for i, j in pairs:
        lower = np.maximum(left[i], theta * left[j])
        upper = np.minimum(right[i], theta * right[j])
        overlap = (overlap_primitive(upper, u) - overlap_primitive(lower, u))
        yield np.where(lower < upper, overlap, 0.0) * norms[i] * norms[j] / theta


def gaussian_columns(theta, u, widths, pairs):
    # The normalized features are proportional to s^2 exp(-s^2/(2*p^2))
    # with a factor p^(-5/2) for width p. Integrating each product against
    # sinc gives this expression; the Gram factors keep the full kernel PSD.
    for i, j in pairs:
        variance = 1 / (widths[i]**-2 + (theta * widths[j])**-2)
        x = variance * u**2
        yield (2 * variance / (widths[i] * widths[j]))**2.5 / theta**2 * (1 - x / 3) * np.exp(-x / 2)


def radial_interpolation(u, knots, theta):
    n = len(knots)
    k = np.minimum(np.searchsorted(knots, u, side="right") - 1, n - 2)
    fraction = (u - knots[k]) / (knots[k + 1] - knots[k])
    rows = np.arange(len(u))
    active = u <= knots[-1]
    return sparse.coo_matrix(
        (np.concatenate([-(1 - fraction[active]) * theta[active], -fraction[active] * theta[active]]),
         (np.tile(rows[active], 2), np.concatenate([k[active], k[active] + 1]))),
        shape=(len(u), n),
    ).tocsr()


def fit(args):
    edges = np.round(np.geomspace(args.frequency_min, args.frequency_max, args.bins + 1), 5)
    gaussian_widths = np.sqrt(edges[1:] * edges[:-1])
    if args.extra_widths:
        if not args.gaussian:
            raise ValueError("Additional Gaussian widths require --gaussian.")
        gaussian_widths = np.r_[gaussian_widths, args.extra_widths]
        args.bins = len(gaussian_widths)
        edges = np.round(np.geomspace(args.frequency_min, args.frequency_max, args.bins + 1), 5)
    norms = np.round(np.sqrt(3 / np.diff(edges**3)), 7)
    knots = np.linspace(0, args.cutoff, args.knots + 1)
    tnodes = np.unique(np.r_[np.linspace(1 / args.theta, 1, args.theta), 0.95, 0.975, 0.99])
    if args.short:
        knots = np.unique(np.r_[knots, np.linspace(0, .18, args.short + 1)])
        tnodes = np.unique(np.r_[tnodes, np.linspace(.905, 1, 13)])
    unodes = np.unique(np.r_[knots, np.linspace(0, args.span, args.radial + 1)])
    theta, u = (v.ravel() for v in np.meshgrid(tnodes, unodes, indexing="ij"))
    pairs = np.column_stack(np.where(np.ones((args.bins, args.bins), dtype=bool)))
    rhs = -theta**3
    alpha_column = -theta**3 * u * (1 + theta)
    columns = (gaussian_columns(theta, u, gaussian_widths, pairs) if args.gaussian
               else spectral_columns(theta, u, edges, norms, pairs))
    numerical_features = np.column_stack(list(columns))
    numerical_features *= (2 * theta**3 * u)[:, None]
    interp = radial_interpolation(u, knots, np.ones_like(theta)) + radial_interpolation(theta * u, knots, theta**6)
    fixed = sparse.hstack((alpha_column[:, None], interp), format="csc")
    radial_cost = np.zeros(len(knots))
    width = np.diff(knots)
    radial_cost[:-1] += 4 * np.pi * width * (2 * knots[:-1] + knots[1:]) / 6
    radial_cost[1:] += 4 * np.pi * width * (knots[:-1] + 2 * knots[1:]) / 6
    fixed_cost = np.r_[1.0, radial_cost]
    widths = np.geomspace(2.0, 26.0, 20) if args.geometry else np.empty(0)
    if args.geometry:
        # Independent PSD inequality tested against rho(x)rho(y).
        variance = widths[None, :]**2 * (theta**2 / (1 + theta**2))[:, None]
        squared = variance * u[:, None]**2
        geometry = ((2 * u * theta**6 * (2 / (1 + theta**2))**2.5)[:, None]
                    * (1 - squared / 3) * np.exp(-squared / 2))
        fixed = sparse.vstack((
            sparse.hstack((fixed, geometry)),
            sparse.hstack((sparse.csc_matrix((len(u), 1)), interp, geometry)),
        ), format="csc")
        rhs = np.r_[rhs, np.zeros(len(u))]
    # One independent Gram factor per initial column. Pricing extends the dictionary
    # in the complete finite matrix cone, including signed spectral amplitudes.
    directions = np.eye(args.bins)
    if args.seed:
        raw = json.loads(Path(args.seed).read_text())
        historical = np.asarray(raw["gram_factors"])
        if args.gaussian:
            old_basis = raw.get("gaussian_widths", [])
            if not len(old_basis) or not np.array_equal(gaussian_widths[:len(old_basis)], old_basis):
                raise ValueError("Seed Gaussian widths must be a prefix of the spectral basis.")
            historical = np.pad(historical, ((0, 0), (0, args.bins-len(old_basis))))
        elif not np.array_equal(edges, raw["edges"]) or raw.get("gaussian_widths"):
            raise ValueError("Seed must have the same spectral basis.")
        directions = np.vstack((directions, historical / np.linalg.norm(historical, axis=1)[:, None]))
    if args.scalar:
        directions = np.empty((0, args.bins))
    features = (numerical_features @
                (directions[:, :, None] * directions[:, None, :]).reshape(len(directions), args.bins**2).T)
    for iteration in range(args.iterations + 1):
        active_features = np.vstack((features, np.zeros_like(features))) if args.geometry else features
        problem = sparse.hstack((fixed, active_features), format="csc")
        obj = np.r_[fixed_cost, np.zeros(len(widths) + len(directions))]
        bounds = [(0, None)] * len(fixed_cost)
        bounds[-1] = (0, 0)
        bounds += [(0, None)] * (len(widths) + len(directions))
        sol = linprog(obj, A_ub=problem, b_ub=rhs, bounds=bounds, method="highs",
                      options={"dual_feasibility_tolerance": 1e-8, "primal_feasibility_tolerance": 1e-8})
        if not sol.success:
            raise RuntimeError(sol.message)
        dual_matrix = (sol.ineqlin.marginals[:len(u)] @ numerical_features).reshape(args.bins, args.bins)
        dual_matrix = (dual_matrix + dual_matrix.T) / 2
        eig, vec = np.linalg.eigh(dual_matrix)
        print(f"{iteration:3d} {sol.fun:.10f} alpha={sol.x[0]:.7f} pricing={eig[-1]:.4g} columns={len(directions)}", flush=True)
        root = (np.sqrt(sol.x[len(fixed_cost) + len(widths):, None]) * directions)
        data = {
            "numeric_objective": sol.fun,
            "alpha": sol.x[0],
            "knots": knots.tolist(),
            "h": sol.x[1:len(fixed_cost)].tolist(),
            "edges": edges.tolist(),
            "norms": norms.tolist(),
            "gram_factors": root[np.linalg.norm(root, axis=1) > 0].tolist(),
            "geometry_widths": widths.tolist(),
            "geometry_weights": sol.x[len(fixed_cost):len(fixed_cost) + len(widths)].tolist(),
            "gaussian_widths": gaussian_widths.tolist() if args.gaussian else [],
            "pricing_violation": float(eig[-1]),
            "constraint_count": len(rhs),
        }
        if args.output:
            Path(args.output).write_text(json.dumps(data, indent=2) + "\n")
        if args.scalar or iteration == args.iterations or eig[-1] < args.tolerance:
            return
        added = vec[:, -args.price:][:, eig[-args.price:] > args.tolerance].T
        new_features = numerical_features @ (
            added[:, :, None] * added[:, None, :]).reshape(len(added), args.bins**2).T
        directions = np.vstack((directions, added))
        features = np.column_stack((features, new_features))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bins", type=int, default=18)
    parser.add_argument("--frequency-min", type=float, default=1.0)
    parser.add_argument("--frequency-max", type=float, default=16.0)
    parser.add_argument("--theta", type=int, default=40)
    parser.add_argument("--radial", type=int, default=150)
    parser.add_argument("--span", type=float, default=3.5)
    parser.add_argument("--cutoff", type=float, default=2.0)
    parser.add_argument("--knots", type=int, default=100)
    parser.add_argument("--iterations", type=int, default=32)
    parser.add_argument("--price", type=int, default=4)
    parser.add_argument("--tolerance", type=float, default=1e-7)
    parser.add_argument("--scalar", action="store_true")
    parser.add_argument("--geometry", action="store_true")
    parser.add_argument("--gaussian", action="store_true")
    parser.add_argument("--seed")
    parser.add_argument("--extra-widths", type=float, nargs="+")
    parser.add_argument("--short", type=int, default=0,
                        help="Increase knot resolution below u=0.18.")
    parser.add_argument("--output")
    fit(parser.parse_args())


if __name__ == "__main__":
    main()
