import argparse
import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / name) for name in ("kernel_general", "frontier_beyond")]
from endpoint_kernel_search import interior_point
from polynomial_gram import add, compositions, exact_blocks, monomial, multiply, permute, recover, scale, variables

ONE = monomial(0, 0, 0, 0)
SWAP_ANCHORS = (2, 1, 0, 3)
SWAP_NODES = (0, 3, 2, 1)
ROTATE = (3, 0, 1, 2)


@dataclass(frozen=True)
class Block:
    family: str
    powers: tuple
    weight: str
    basis: str
    indices: tuple


def powers(poly, bound):
    result = [ONE]
    for _ in range(bound):
        result.append(multiply(result[-1], poly))
    return result


def geometry(coordinates):
    p, q, r, u = variables(4)
    if coordinates == "original":
        x, y, z, w = p, q, r, u
        p, q, r, u = [scale(add(a, scale(b, sign)), Fraction(1, 2))
                      for a, b, sign in ((x, z, 1), (x, z, -1), (y, w, 1), (y, w, -1))]
    else:
        x, y, z, w = (add(p, q), add(r, u), add(p, scale(q, -1)), add(r, scale(u, -1)))
    return (x, y, z, w), (p, q, r, u)


def factor_data(coordinates):
    (x, y, z, w), (p, q, r, _) = geometry(coordinates)
    factors = (p, r, scale(add(p, r), Fraction(1, 2)),
               scale(add(x, y), Fraction(1, 2)), scale(add(z, w), Fraction(1, 2)),
               scale(add(y, z), Fraction(1, 2)), scale(add(w, x), Fraction(1, 2)))
    weights = {"one": ONE, "p": p, "x": x, "xz": add(multiply(p, p), scale(multiply(q, q), -1)),
               "xyzw": multiply(x, y, z, w), "opposite_nodes": multiply(y, w)}
    return factors, weights


def target(degree, root, coordinates, near_balanced=False):
    nodes, _ = geometry(coordinates)
    partial = [ONE] + [{} for _ in range(degree)]
    for node in nodes:
        sequence = powers(powers(node, root)[-1], degree)
        partial = [add(*(multiply(partial[i-j], sequence[j]) for j in range(i+1)
                         if partial[i-j])) for i in range(degree+1)]
    if near_balanced:
        q, r = divmod(degree, 4)
        orbit = sorted(set(permutations((q+1,)*r+(q,)*(4-r))))
        reference = add(*(multiply(*(powers(node, root*exponent)[-1]
                                     for node, exponent in zip(nodes, term))) for term in orbit))
        norm = Fraction(comb(degree+3, 3), len(orbit))
    else:
        reference = multiply(*(powers(node, degree*root//4)[-1] for node in nodes))
        norm = comb(degree+3, 3)
    out = add(partial[-1], scale(reference, -norm))
    return {key: 2*value for key, value in out.items() if value}


def block_specs(degree, root, orders, *, weights, basis, schur, node_weight=False, budget=None,
                single=False, separable=False):
    opposite, total, edge = orders
    exponents = ((a, b, c) for a in range(opposite+1) for b in range(opposite+1)
                 for c in range(total+1) if budget is None or a+b+c <= budget)
    for a, b, c in exponents:
        if single and a+b+c and (a, b, c) != (opposite, opposite, total):
            continue
        for d in range(edge+1 if separable else 1):
            numerator_degree = degree*root+a+b+c+4*d
            names = ["p" if numerator_degree % 2 else "one"]
            if weights:
                names.extend(["x"] if numerator_degree % 2 else ["xz"])
            if node_weight and numerator_degree >= 4:
                names.extend(["opposite_nodes"] if not numerator_degree % 2 else [])
            for weight in names:
                adjusted = numerator_degree - {"p": 1, "x": 1, "one": 0, "xz": 2,
                                               "opposite_nodes": 2}[weight]
                for parity in ((None,) if weight == "x" else (0, 1)):
                    indices = tuple((i, j, k) for i, j, k in compositions(adjusted//2, 3)
                                    if ((basis in ("centered", "sparse") and j+k and
                                         (parity is None or j % 2 == parity))
                                        or (basis == "monomial" and (parity is None or
                                            (i >= j if parity == 0 else i > j)) and
                                         (parity != 0 or k or i != adjusted//2) and
                                         (parity is not None or k or i != adjusted//2))))
                    if indices:
                        yield Block("opposite", (a, b, c, d, d, d, d), weight, basis, (parity, indices))
    if not schur:
        return
    for c in range(total+1):
        if (degree*root+c) % 2:
            continue
        for b in range(edge+1):
            for weight in (("one", "xyzw") if weights else ("one",)):
                n = (degree*root+c)//2+b-2*(weight == "xyzw")
                for parity in (0, 1):
                    indices = tuple(i for i in range(1, n+1) if i % 2 == parity)
                    if indices:
                        yield Block("schur", (0, 0, c, b, b, 0, 0), weight, "centered", (parity, indices))


def polynomial_basis(block, nodes, centers, base_degree):
    x, y, z, _ = nodes
    p, q, _, _ = centers
    parity, indices = block.indices
    if block.family == "schur":
        degree = (sum(block.powers) + base_degree)//2-2*(block.weight == "xyzw")
        edge_mean = powers(scale(add(x, y), Fraction(1, 2)), degree)
        edge_difference = powers(scale(add(x, scale(y, -1)), Fraction(1, 2)), degree)
        return [multiply(edge_mean[degree-i], edge_difference[i]) for i in indices]
    degree = sum(indices[0])
    if block.basis == "centered":
        p_powers, q_powers, h_powers = [powers(arg, degree) for arg in (p, q, add(y, scale(p, -1)))]
        return [multiply(p_powers[i], q_powers[j], h_powers[k]) for i, j, k in indices]
    if block.basis == "sparse":
        p_powers, q_powers, y_powers = [powers(arg, degree) for arg in (p, q, y)]
        return [multiply(p_powers[i], q_powers[j],
                         y_powers[k] if j else add(y_powers[k], scale(p_powers[k], -1)))
                for i, j, k in indices]
    x_powers, z_powers, y_powers = [powers(arg, degree) for arg in (x, z, y)]
    result = []
    for i, j, k in indices:
        poly = multiply(x_powers[i], z_powers[j], y_powers[k])
        if parity is not None and i != j:
            poly = add(poly, scale(multiply(x_powers[j], z_powers[i], y_powers[k]), (-1)**parity))
        if parity is None:
            poly = add(poly, scale(x_powers[-1], -1))
        if parity == 0:
            coefficient = -1 if i != j else Fraction(-1, 2)
            poly = add(poly, scale(add(x_powers[-1], z_powers[-1]), coefficient))
        result.append(poly)
    return result


def transformed(poly, coordinates, perm):
    if coordinates == "original":
        return permute(poly, perm)
    result = {}
    for (p, q, r, u), value in poly.items():
        if perm == SWAP_ANCHORS:
            result[p, q, r, u] = (-1)**q*value
        elif perm == SWAP_NODES:
            result[p, q, r, u] = (-1)**u*value
        elif perm == ROTATE:
            result[r, u, p, q] = (-1)**u*value
        elif perm == (3, 2, 1, 0):
            result[r, u, p, q] = (-1)**(q+u)*value
        else:
            raise ValueError(perm)
    return result


def build(degree, root, orders, coordinates, near_balanced=False, **options):
    nodes, centers = geometry(coordinates)
    factors, weights = factor_data(coordinates)
    opposite, total, edge = orders
    common = (opposite, opposite, total, edge, edge, edge, edge)
    factor_powers = [powers(factor, order) for factor, order in zip(factors, common)]

    @lru_cache(maxsize=None)
    def denominator(powers_tuple):
        return multiply(*(factor[order] for factor, order in zip(factor_powers, powers_tuple)))

    columns, specs = [], []
    for spec in block_specs(degree, root, orders, **options):
        left = polynomial_basis(spec, nodes, centers, degree*root)
        perm = SWAP_NODES if spec.family == "opposite" else (3, 2, 1, 0)
        right = [transformed(f, coordinates, perm) for f in left]
        clearing = denominator(tuple(a-b for a, b in zip(common, spec.powers)))
        anchor_weight = weights[spec.weight]
        block = []
        for i, j in combinations_with_replacement(range(len(left)), 2):
            poly = multiply(left[i], right[j])
            if i != j:
                poly = add(poly, multiply(left[j], right[i]))
            poly = multiply(poly, anchor_weight)
            if spec.weight == "x":
                poly = add(poly, transformed(poly, coordinates, SWAP_ANCHORS))
            poly = multiply(poly, clearing)
            poly = add(poly, transformed(poly, coordinates, ROTATE))
            block.append({key: value for key, value in poly.items() if value})
        columns.extend(block)
        specs.append(spec)
    return columns, specs, multiply(denominator(common), target(degree, root, coordinates, near_balanced)), common


def rows_from_columns(columns, rhs, degree, coordinates):
    # Every column and the target are invariant under the dihedral group.
    if coordinates == "pair":
        keys = [p for p in compositions(degree, 4) if not p[1] % 2 and not p[3] % 2
                and p[:2] <= p[2:]]
    else:
        keys = [p for p in compositions(degree, 4)
                if p[0] <= p[2] and p[1] <= p[3] and (p[0], p[2]) <= (p[1], p[3])]
    rows = [tuple(column.get(key, 0) for column in columns)+(rhs.get(key, 0),) for key in keys]
    return [row for row in rows if any(row)]


def storable(spec):
    parity, indices = spec.indices
    return {"family": spec.family, "denominator_powers": spec.powers,
            "weight": spec.weight, "basis": spec.basis, "parity": parity, "indices": indices}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("degree", type=int)
    parser.add_argument("--root", type=int, default=1)
    parser.add_argument("--near-balanced", action="store_true")
    parser.add_argument("--opposite", type=int, default=0)
    parser.add_argument("--total", type=int, default=0)
    parser.add_argument("--edge", type=int, default=0)
    parser.add_argument("--schur", action="store_true")
    parser.add_argument("--weights", action="store_true")
    parser.add_argument("--node-weight", action="store_true")
    parser.add_argument("--basis", default="centered", choices=("centered", "monomial", "sparse"))
    parser.add_argument("--coordinates", default="pair", choices=("pair", "original"))
    parser.add_argument("--budget", type=int)
    parser.add_argument("--single", action="store_true")
    parser.add_argument("--separable", action="store_true")
    parser.add_argument("--iterations", type=int, default=150)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--skip-recovery", action="store_true")
    parser.add_argument("--try-near", type=float, default=0)
    parser.add_argument("--print-spectra", action="store_true")
    parser.add_argument("--dual", action="store_true")
    parser.add_argument("--tolerance", default=1e-10, type=float)
    args = parser.parse_args()
    if args.degree*args.root % 4 and not args.near_balanced:
        parser.error("use a root substitution or --near-balanced")
    orders = (args.opposite, args.total, args.edge)
    columns, specs, rhs, common = build(args.degree, args.root, orders, args.coordinates,
                                       near_balanced=args.near_balanced,
                                       weights=args.weights, basis=args.basis, schur=args.schur,
                                       node_weight=args.node_weight, budget=args.budget, single=args.single,
                                       separable=args.separable)
    degree = args.degree*args.root+sum(common)
    sizes = [len(block.indices[1]) for block in specs]
    rows = rows_from_columns(columns, rhs, degree, args.coordinates)
    metadata = {"degree": args.degree, "root": args.root, "orders": orders, "coordinates": args.coordinates,
                "near_balanced": args.near_balanced, "weights": args.weights,
                "node_weight": args.node_weight, "basis": args.basis,
                "schur": args.schur, "budget": args.budget, "single": args.single, "separable": args.separable,
                "equations": len(rows),
                "block_sizes": sizes, "cleared_degree": degree}
    print(json.dumps(metadata), flush=True)
    if args.dual:
        from gram_solver import solve
        point, dual, diagnostic = solve(sizes, rows, args.iterations, tolerance=args.tolerance)
        dual_matrices = list(exact_blocks(np.array(rows, dtype=float)[:, :-1].T@dual, sizes))
        for matrix in dual_matrices:
            for i in range(len(matrix)):
                for j in range(len(matrix)):
                    if i != j:
                        matrix[i][j] /= 2
        print(json.dumps({"dual": dual.tolist(), "dual_rhs": float(np.array(rows, dtype=float)[:, -1]@dual),
                          "dual_spectra": [np.linalg.eigvalsh(matrix).tolist()
                                           for matrix in dual_matrices]}), flush=True)
    else:
        point, diagnostic = interior_point(sizes, [(list(row[:-1]), row[-1], 0) for row in rows],
                                           [1]*len(columns), args.iterations)
    print(json.dumps(diagnostic), flush=True)
    result = {**metadata, "solver": diagnostic, "exact_status": "not_recovered"}
    if point is not None and args.print_spectra:
        print(json.dumps({"spectra": [np.linalg.eigvalsh(matrix).tolist()
                                     for matrix in exact_blocks(point, sizes)]}), flush=True)
    if point is not None and diagnostic["scaled_minimum_eigenvalue"] > -args.try_near and not args.skip_recovery:
        exact = recover(rows, point, sizes)
        if exact is not None:
            matrices, pivots = exact
            result.update(exact_status="recovered", common_denominator_powers=common,
                          blocks=[{**storable(spec), "matrix": matrix, "ldl_pivots": block_pivots}
                                  for spec, matrix, block_pivots in zip(specs, matrices, pivots)])
    if args.output:
        if args.output.resolve().parent != HERE:
            parser.error("write results inside the assault_quartic directory")
        args.output.write_text(json.dumps(result, default=str, indent=2)+"\n")


if __name__ == "__main__":
    main()
