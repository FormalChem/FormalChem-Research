"""Generate the rational Gram certificates for the three blown-up angular intervals.

Run with Python -B and one BLAS thread. The search uses NumPy, SciPy,
Clarabel, python-flint and SCS. The verification entry point uses exact
rational arithmetic.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
import gzip
from itertools import combinations_with_replacement, product
import json
from math import sqrt
from pathlib import Path
import sys

from flint import fmpq_mat
import numpy as np
from scipy import sparse

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "assault_e55_4spec"))

from corner import model as corner_model
from exact import pivot_signs
from search import affine_system, exact_blocks, projected, recover


PATH = [0, 0, 0, 0, 0]
INTERVALS = [(Q(0), Q(1, 2), Q(1, 4), 7500),
             (Q(1, 4), Q(3, 4), Q(1, 4), 5500),
             (Q(3, 4), Q(1), Q(1, 8), 5500)]


def high_center_coordinates(basis, step):
    """Enforce the rank-one angular Taylor terms for paths through labels 0 and 1."""
    rows = defaultdict(dict)
    for column, (terms, _) in enumerate(basis):
        constant = defaultdict(Q)
        difference = defaultdict(Q)
        for radial, angular, paths, coefficient in terms:
            if angular == 0 and (0, 0) in paths:
                constant[radial] += coefficient
            if angular == 1:
                for path in ((0, 1), (1, 0), (1, 1)):
                    difference[path, radial] += coefficient*((path in paths)-((0, 0) in paths))
        # If r and q are the radial and angular projective coordinates,
        # x = step*r*q/((1+r)*(1+q)). The first angular derivative of the
        # relative one-high-label kernel factor on path p is sum(p)*step*r/(1+r).
        for path in ((0, 1), (1, 0), (1, 1)):
            for radial in range(4):
                value = (difference[path, radial] + difference[path, radial-1]
                         - step*sum(path)*constant[radial-1])
                if value:
                    rows[path, radial][column] = value
    active = set().union(*(row.keys() for row in rows.values()))
    order = sorted(active, key=lambda j: -max(abs(row.get(j, 0)) for row in rows.values()))
    order.extend(i for i in range(len(basis)) if i not in active)
    matrix = fmpq_mat([[str(row.get(index, 0)) for index in order] for row in rows.values()])
    reduced, rank = matrix.rref()
    pivots = [next(j for j in range(len(order)) if reduced[i, j]) for i in range(rank)]
    free = [j for j in range(len(order)) if j not in pivots]
    coordinates = [[] for _ in order]
    for index, j in enumerate(free):
        coordinates[order[j]] = [(index, Q(1))]
    for i, j in enumerate(pivots):
        coordinates[order[j]] = [(index, -Q(str(reduced[i, c])))
                                 for index, c in enumerate(free) if reduced[i, c]]
    features = [[] for _ in free]
    norms = [0.] * len(free)
    for (terms, norm), mapping in zip(basis, coordinates):
        for index, factor in mapping:
            features[index].extend((r, u, paths, value*factor) for r, u, paths, value in terms)
            norms[index] = max(norms[index], norm*abs(float(factor)))
    return list(zip(features, norms)), coordinates


def low_center_coordinates(center, radial, angular, basis, width):
    """Couple the low-flat paths whose labels coalesce at u=0."""
    def index(power, paths):
        return next(i for i, (terms, _) in enumerate(basis)
                    if terms == [(2, power, paths, Q(1))])

    couplings = {}
    if (radial, angular) == (1, 0) and center in (0, 1):
        base = index(0, ((0, 2), (1, 2)))
        first = index(1, ((0, 2),))
        couplings[index(1, ((1, 2),))] = [(base, width), (first, Q(1))]
    if (radial, angular) == (1, 1) and center in (0, 1):
        couplings[index(0, ((2, 1),))] = [(index(0, ((2, 0),)), Q(1))]
    if (radial, angular) == (1, 1) and center == 2:
        base = index(0, tuple(product(range(2), repeat=2)))
        for j in (0, 1):
            couplings[index(1, ((1, j),))] = [(index(1, ((0, j),)), Q(1)), (base, width)]
    features = list(basis)
    coordinates = [couplings.get(i, [(i, Q(1))]) for i in range(len(basis))]
    removed = sorted(couplings)
    for remove, mapping in couplings.items():
        added, added_scale = basis[remove]
        for keep, factor in mapping:
            terms, norm = features[keep]
            features[keep] = (terms+[(r, u, paths, value*factor) for r, u, paths, value in added],
                              max(norm, abs(float(factor))*added_scale))
    for remove in reversed(removed):
        del features[remove]
    coordinates = [[(j-sum(j > remove for remove in removed), factor) for j, factor in terms]
                   for terms in coordinates]
    return features, coordinates


def left_face(model, width, radius):
    """Change coordinates in the same rational coefficient equations."""
    blocks, equations, _ = model
    reduced_blocks = []
    new_scales = []
    replacements = []
    for center, radial, angular, basis in blocks:
        if center == 3 and angular == 0:
            features, coordinates = high_center_coordinates(basis, radius*width)
        else:
            features, coordinates = low_center_coordinates(center, radial, angular, basis, width)
        packed = {}
        for i, j in combinations_with_replacement(range(len(features)), 2):
            packed[i, j] = len(new_scales)
            new_scales.append(features[i][1]*features[j][1])
        for i, j in combinations_with_replacement(range(len(basis)), 2):
            replacements.append([(packed[min(a, b), max(a, b)], left*right)
                                 for (a, left), (b, right) in product(coordinates[i], coordinates[j])])
        reduced_blocks.append((center, radial, angular, features))
    reduced_equations = []
    for row, rhs in equations:
        reduced = defaultdict(Q)
        for column, value in row.items():
            for index, weight in replacements[column]:
                reduced[index] += weight*value
        reduced = {index: value for index, value in reduced.items() if value}
        if reduced or rhs:
            assert reduced
            reduced_equations.append((reduced, rhs))
    return reduced_blocks, reduced_equations, np.array(new_scales)


def optimize_left(sizes, equations, scales, iterations):
    import scs

    linear, target = affine_system(equations, scales)
    weights = np.concatenate([np.where(np.triu_indices(n)[0] == np.triu_indices(n)[1], 1., sqrt(2))
                              for n in sizes])
    affine = sparse.vstack((linear, -sparse.diags(weights)), format="csc")
    rhs = np.r_[target, -1e-7*(weights == 1)]
    solution = scs.solve({"A": affine, "b": rhs, "c": np.zeros(len(scales))},
                         {"z": len(target), "s": sizes}, eps_abs=1e-10, eps_rel=1e-10,
                         max_iters=iterations, verbose=False, acceleration_lookback=20)
    values = solution["x"]
    info = solution["info"]
    return values*scales, {"solver": info["status"], "steps": info["iter"],
                           "min_eigenvalue": min(float(np.linalg.eigvalsh(g)[0])
                                                 for g in exact_blocks(values, sizes)),
                           "scaled_residual": float(np.max(abs(linear@values-target)))}


def search(lower, upper, radius, iterations):
    vertices = ((lower*radius, radius), (upper*radius, radius), (Q(0), Q(0)))
    model = corner_model(vertices, 5, 0, True, True, True)
    if model is None:
        raise ArithmeticError("the proposed basis omits a nonzero coefficient")
    blocks, equations, scales = left_face(model, upper, radius) if lower == 0 else model
    sizes = [len(basis) for _, _, _, basis in blocks]
    interval = [str(lower), str(upper)]
    print(json.dumps({"interval": interval, "radius": str(radius), "sizes": sizes,
                      "rows": len(equations), "columns": len(scales)}), flush=True)
    if lower == 0:
        values, evidence = optimize_left(sizes, equations, scales, iterations)
    else:
        values, evidence = projected(sizes, equations, scales, iterations, orthogonal=True)
    print(json.dumps(evidence), flush=True)
    if evidence["min_eigenvalue"] <= 0:
        raise ArithmeticError(f"no positive numerical Gram blocks on {interval}")
    exact = recover(sizes, equations, scales, values)
    if exact is None or not all(all(pivot_signs(matrix) or [0])
                                for matrix in exact_blocks(exact, sizes)):
        raise ArithmeticError(f"no strictly positive rational Gram blocks on {interval}")
    print(json.dumps({"interval": interval, "status": "exact_feasible"}), flush=True)
    return {
        "path": PATH, "degree": 5, "permutation": [1, 2, 0], "angular_interval": interval,
        "radius": str(radius), "angular_elevation": 0,
        "corner_blocks": [
            [center, radial, angular,
             [[[r, u, paths, str(value)] for r, u, paths, value in terms] for terms, _ in basis]]
            for center, radial, angular, basis in blocks
        ],
        "packed": list(map(str, exact)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interval", nargs=2, type=Q)
    parser.add_argument("--radius", type=Q)
    parser.add_argument("--iterations", type=int)
    parser.add_argument("--output", type=Path, default=HERE / "corner_certificates.jsonl.gz")
    args = parser.parse_args()
    setups = INTERVALS
    if args.interval is not None:
        lower, upper = args.interval
        radius = args.radius if args.radius is not None else Q(1, 4)
        iterations = args.iterations if args.iterations is not None else (7500 if lower == 0 else 5500)
        if not (0 <= lower < upper <= 1 and Q(1, 32) <= radius <= 1 and iterations > 0):
            parser.error("invalid interval, radius or iteration limit")
        setups = [(lower, upper, radius, iterations)]
    elif args.radius is not None or args.iterations is not None:
        parser.error("interval overrides require --interval")
    records = [search(*setup) for setup in setups]
    opener = gzip.open if args.output.suffix == ".gz" else open
    with opener(args.output, "wt") as handle:
        for record in records:
            handle.write(json.dumps(record, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
