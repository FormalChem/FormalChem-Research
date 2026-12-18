"""Refit alpha and a piecewise-linear majorant for fixed Gaussian Gram factors."""

import argparse
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

from optimize import C_ONE, Block, FastBlock, load, radial_matrix, save, scan


def compact_knots():
    return np.r_[0, .008, .025, .051, .077, .104, .133, .165, .2, .24, .285,
                 .33, .38, .43, .48, .54, .61, .68, .76, .85, .95, 1.07, 1.20, 1.35, 1.5]


def candidates(knots, size, compact):
    theta = np.unique(np.r_[np.geomspace(2**-13, .11, 42), np.linspace(.1, 1, size),
                            1-np.geomspace(1e-7, .06, 28)])
    u = np.unique(np.r_[knots, np.linspace(0, 2.4, size*5), np.geomspace(1e-7, .16, 360),
                        np.linspace(.00005, .023, 40 if compact else 380)])
    return np.vstack([np.column_stack((np.full(len(u), t), u)) for t in theta])


def fit(points, knots, blocks, args):
    t, u = points.T
    required = np.empty(len(t))
    cuts = np.r_[0, np.flatnonzero(t[1:] != t[:-1])+1, len(t)]
    for start, end in zip(cuts, cuts[1:]):
        theta = t[start]
        radial = np.ascontiguousarray(u[start:end])
        required[start:end] = 1 + sum(b.values(theta, radial) for b in blocks)/theta**3
    local = radial_matrix(u, knots)
    dilated = radial_matrix(t*u, knots)
    # Cap the numerical row scaling when theta is extremely small.
    weight = np.minimum(1., (t/.08)**3)
    lhs = sparse.hstack(((u*(1+t))[:, None],
                         local.multiply((1/t**3)[:, None])+dilated.multiply(t[:, None]**3)), format="csc")
    buffer = args.margin*np.maximum(0, np.minimum(1, (knots[-1]-u)/.13))
    buffer += args.short_margin*np.maximum(0, np.minimum(1, (.025-u)/.009))
    delta = np.diff(knots)
    cost = np.zeros(len(knots))
    cost[:-1] += 4*np.pi*delta*(2*knots[:-1]+knots[1:])/6
    cost[1:] += 4*np.pi*delta*(knots[:-1]+2*knots[1:])/6
    result = linprog(np.r_[1, cost], A_ub=-lhs.multiply(weight[:, None]).tocsc(),
                    b_ub=-(required+buffer)*weight, method="highs",
                    bounds=[(0, None)]*len(knots)+[(0, 0)],
                    options=dict(primal_feasibility_tolerance=1e-9, dual_feasibility_tolerance=1e-9))
    if not result.success:
        raise RuntimeError(result.message)
    assert result.fun >= C_ONE, result.fun
    return result.x[0], result.x[1:], result.fun


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--size", type=int, default=75)
    parser.add_argument("--scan-size", type=int, default=220)
    parser.add_argument("--refine", type=int, default=3)
    parser.add_argument("--margin", type=float, default=.0002)
    parser.add_argument("--short-margin", type=float, default=.001)
    args = parser.parse_args()
    data = load(args.seed)
    if any(b["kind"] != "exchange" for b in data["blocks"]):
        parser.error("the fixed-kernel repair requires exchange blocks")
    knots = compact_knots() if args.compact else np.unique(
        np.r_[data["knots"], np.geomspace(2e-6, .028, 115), np.linspace(.003, .013, 81)])
    fast = [FastBlock(Block(**b)) for b in data["blocks"] if b["factors"]]
    points = candidates(knots, args.size, args.compact)
    for iteration in range(args.refine+1):
        alpha, h, objective = fit(points, knots, fast, args)
        data.update(alpha=alpha, h=h.tolist(), knots=knots.tolist(),
                    numeric_objective=objective, constraint_count=len(points))
        print(f"repair {iteration}: C={objective:.12f}, alpha={alpha:.12f}, "
              f"knots={len(knots)}, rows={len(points)}", flush=True)
        save(args.output, data)
        added, peak, scaled = scan(data, args.scan_size, 1e-11, details=True)
        data.update(scan_peak=peak, scaled_scan_peak=scaled)
        save(args.output, data)
        if not len(added):
            break
        points = np.unique(np.vstack((points, added)), axis=0)


if __name__ == "__main__":
    main()
