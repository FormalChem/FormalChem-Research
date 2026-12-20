import argparse
import json
import sys
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kernel_general"))
from polynomial_gram import (add, compositions, exact_blocks, ldl_pivots,
                             monomial, multiply, scale, variables)


def defect_polynomial(degree, root):
    target = {tuple(root * i for i in exponents): 1 for exponents in compositions(degree, 3)}
    diagonal = (degree * root // 3,) * 3
    target[diagonal] = target.get(diagonal, 0) - comb(degree + 2, 2)
    return target


def factors():
    c, s, t = variables(3)
    cubes = monomial(3, 0, 0), monomial(0, 3, 0), monomial(0, 0, 3)
    return (
        add(c, s), add(c, t), add(s, t), add(c, s, t),
        add(cubes[0], cubes[1]), add(cubes[0], cubes[2]), add(cubes[1], cubes[2]),
        add(multiply(c, s), multiply(c, t), multiply(s, t)), add(*cubes),
    )


def factor_product(powers):
    return multiply(monomial(0, 0, 0), *(factor for f, power in zip(factors(), powers)
                                         for factor in [f] * power))


def problem(degree, options, legacy=False, elementary=0, triple_cube=0):
    a, b, k, a3, b3 = options
    root = 1 if degree % 3 == 0 else 3
    c, s, t = variables(3)
    difference = multiply(add(s, scale(c, -1)), add(t, scale(c, -1)))
    pair, pair3 = max(a, b), max(a3, b3)
    common = (pair, pair, pair, k, pair3, pair3, pair3, elementary, triple_cube)
    degrees = (1, 1, 1, 1, 3, 3, 3, 2, 3)
    cleared_degree = degree*root + sum(i*j for i, j in zip(common, degrees))
    target = multiply(defect_polynomial(degree, root), factor_product(common))
    keys = sorted(exponents for exponents in compositions(cleared_degree, 3)
                  if tuple(sorted(exponents)) == exponents)
    metadata = []
    columns = []
    for p, q, r, h, ell in product(range(b+1), range(k+1), range(b3+1),
                                     range(elementary+1), range(triple_cube+1)):
        # Changing a or a3 below their maxima is covered by multiplying each
        # Gram feature by the missing factors in (c+s) and (c^3+s^3).
        # The full homogeneous basis also absorbs s*t and c^2 weights.
        denominator = (a, a, p, q, a3, a3, r, h, ell)
        total = degree*root-2 + sum(i*j for i, j in zip(denominator, degrees))
        power = total % 2
        feature_degree = total // 2
        first_feature = int(legacy and bool(p or r))
        size = feature_degree + 1 - first_feature
        metadata.append({"denominator_powers": denominator, "center_power": power,
                         "feature_degree": feature_degree, "first_feature": first_feature,
                         "size": size})
        remaining = tuple(x-y for x, y in zip(common, denominator))
        weight = multiply(difference, monomial(power, 0, 0), factor_product(remaining))
        for i, j in combinations_with_replacement(range(first_feature, feature_degree+1), 2):
            column = dict.fromkeys(keys, 0)
            for u, v in ((i, j),) if i == j else ((i, j), (j, i)):
                for (x, y, z), coefficient in weight.items():
                    m = (x+2*feature_degree-u-v, y+u, z+v)
                    for key in (m, m[1:]+m[:1], m[2:]+m[:2]):
                        if key in column:
                            column[key] += coefficient
            columns.append(list(column.values()))
    rhs = [target.get(key, 0) for key in keys]
    rows = [list(row) for row in zip(*columns, rhs) if any(row)]
    return root, common, metadata, rows


def exact_affine(rows, order=None):
    from flint import fmpq, fmpq_mat

    width = len(rows[0])-1
    if order is None:
        order = list(range(width))
    matrix = [[row[j] for j in order] + [row[-1]] for row in rows]
    reduced, rank = fmpq_mat([[fmpq(str(x)) if isinstance(x, Fraction) else x for x in row]
                              for row in matrix]).rref()
    equations = []
    for i, row in enumerate(reduced.tolist()[:rank]):
        pivot = next(j for j, coefficient in enumerate(row) if coefficient)
        if pivot == width:
            raise ArithmeticError("Inconsistent coefficient equations")
        equations.append((order[pivot], Fraction(str(row[-1])),
                          [(order[j], Fraction(str(row[j]))) for j in range(pivot+1, width)
                           if row[j]]))
    return equations


def fixed_faces(rows, sizes):
    width = len(rows[0])-1
    offsets = np.cumsum([0]+[size*(size+1)//2 for size in sizes])
    while True:
        reduced = exact_affine(rows)
        fixed = {pivot: rhs for pivot, rhs, tail in reduced if not tail}
        free = set(range(width)) - set(fixed)
        faces = []
        for start, size in zip(offsets, sizes):
            index = np.zeros((size, size), dtype=int)
            triangle = np.triu_indices(size)
            index[triangle] = index[triangle[1], triangle[0]] = np.arange(len(triangle[0])) + start
            for i in range(size):
                if fixed.get(index[i, i]) == 0:
                    for column in set(index[i]).intersection(free):
                        row = [0]*(width+1)
                        row[column] = 1
                        faces.append(tuple(row))
        new = sorted(set(faces) - set(map(tuple, rows)))
        if not new:
            return rows
        rows = rows + [list(row) for row in new]


def remove_zero_rows(rows, metadata):
    sizes = [block["size"] for block in metadata]
    rows = fixed_faces(rows, sizes)
    fixed = {pivot: rhs for pivot, rhs, tail in exact_affine(rows) if not tail}
    active_columns = []
    active_blocks = []
    start = 0
    for block, size in zip(metadata, sizes):
        features = block.get("feature_combinations")
        if features is None:
            start_feature = block["first_feature"]
            features = [[[i, "1"]] for i in range(start_feature, start_feature+size)]
        pairs = list(combinations_with_replacement(range(size), 2))
        removed = {i for column, (i, j) in enumerate(pairs, start)
                   if i == j and fixed.get(column) == 0}
        active = [terms for i, terms in enumerate(features) if i not in removed]
        active_columns.extend(column for column, (i, j) in enumerate(pairs, start)
                              if i not in removed and j not in removed)
        start += len(pairs)
        if active:
            active_blocks.append(dict(block, size=len(active), feature_combinations=active))
    restricted = [[row[column] for column in active_columns] + [row[-1]] for row in rows]
    return [row for row in restricted if any(row)], active_blocks


def collapse_rank_one_faces(rows, metadata):
    fixed = {pivot: rhs for pivot, rhs, tail in exact_affine(rows) if not tail}
    old_start = new_start = 0
    substitution = []
    for block in metadata:
        size = block["size"]
        pairs = list(combinations_with_replacement(range(size), 2))
        indexes = {pair: column for column, pair in enumerate(pairs, old_start)}
        groups = [(i, Fraction(1)) for i in range(size)]
        for i, j in pairs:
            if i == j:
                continue
            x, y, z = (fixed.get(indexes[pair]) for pair in ((i, i), (i, j), (j, j)))
            if x is None or x <= 0 or y is None or z is None or x*z != y*y:
                continue
            first, left = groups[i]
            second, right = groups[j]
            if first != second:
                factor = (y/x)*left/right
                groups = [(first, factor*q) if root == second else (root, q)
                          for root, q in groups]
        roots = sorted({root for root, _ in groups})
        columns = {pair: column for column, pair in enumerate(
            combinations_with_replacement(roots, 2), new_start)}
        for i, j in pairs:
            a, x = groups[i]
            b, y = groups[j]
            substitution.append((columns[tuple(sorted((a, b)))], x*y))
        active = block["feature_combinations"]
        block["feature_combinations"] = [
            [[exponent, str(Fraction(value)*weight)]
             for terms, (group, weight) in zip(active, groups) if group == root
             for exponent, value in terms] for root in roots
        ]
        block["size"] = len(roots)
        old_start += len(pairs)
        new_start += len(columns)

    contracted = []
    for row in rows:
        equation = [0]*new_start + [row[-1]]
        for coefficient, (column, weight) in zip(row, substitution):
            if coefficient:
                equation[column] += coefficient*weight
        if any(equation):
            contracted.append(equation)
    return contracted


def solve(rows, sizes, decay=1):
    import clarabel
    from scipy import sparse
    from scipy.linalg import qr

    coefficients = np.array(rows, dtype=float)
    matrix, rhs = coefficients[:, :-1], coefficients[:, -1]
    gram_weights = []
    for size in sizes:
        feature_weights = np.array([decay**min(i, size-1-i) for i in range(size)])
        i, j = np.triu_indices(size)
        gram_weights.extend(feature_weights[i]*feature_weights[j])
    scales = np.array(gram_weights)
    matrix = matrix * scales
    normal = np.maximum(abs(matrix).max(axis=1), abs(rhs))
    matrix, rhs = matrix/normal[:, None], rhs/normal
    u, sigma, v = np.linalg.svd(matrix, full_matrices=False)
    active = sigma > 1e-12*sigma[0]
    rhs_reduced = u[:, active].T @ rhs
    if np.max(abs(u[:, active] @ rhs_reduced-rhs)) > 1e-9:
        raise ArithmeticError("Numerically inconsistent coefficient equations")
    width = len(scales)
    cones = [clarabel.ZeroConeT(int(sum(active)))]
    triplets = []
    nr, nc = 0, 0
    for size in sizes:
        cones.append(clarabel.PSDTriangleConeT(size))
        order = {pair: i+nc for i, pair in enumerate(combinations_with_replacement(range(size), 2))}
        for j in range(size):
            for i in range(j+1):
                triplets.append((nr, order[i, j], -1 if i == j else -np.sqrt(2)))
                if i == j:
                    triplets.append((nr, width, 1))
                nr += 1
        nc += len(order)
    i, j, values = zip(*triplets)
    psd = sparse.csc_matrix((values, (i, j)), shape=(nr, width+1))
    equalities = sparse.csc_matrix(np.c_[v[active], np.zeros(sum(active))])
    linear = sparse.vstack((equalities, psd), format="csc")
    objective = np.r_[np.zeros(width), -1]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_threads = 1
    settings.max_iter = 100
    settings.tol_gap_abs = 1e-11
    settings.tol_feas = 1e-11
    settings.chordal_decomposition_enable = False
    optimizer = clarabel.DefaultSolver(sparse.csc_matrix((width+1, width+1)), objective,
                                       linear, np.r_[rhs_reduced/sigma[active], np.zeros(nr)],
                                       cones, settings)
    result = optimizer.solve()
    candidate = np.array(result.x[:-1])
    eigens = [np.linalg.eigvalsh(block)[0] for block in exact_blocks(candidate, sizes)]
    evidence = {"status": str(result.status), "iterations": result.iterations,
                "affine_rank": int(sum(active)), "maximum_margin": result.x[-1],
                "scaled_minimum_eigenvalues": eigens,
                "scaled_residual": float(max(abs(matrix @ candidate-rhs)))}
    _, _, order = qr(matrix, mode="economic", pivoting=True)
    return candidate*scales, order.tolist(), evidence


def rationalize(rows, candidate, sizes, order):
    equations = exact_affine(rows, order)
    for denominator in (1, 2, 4, 10, 100, 10**3, 10**4, 10**5, 10**6, 10**8, 10**10, 10**12):
        entries = [Fraction(round(float(value)*denominator), denominator) for value in candidate]
        for pivot, rhs, tail in equations:
            entries[pivot] = rhs - sum(coefficient*entries[j] for j, coefficient in tail)
        blocks = list(exact_blocks(entries, sizes))
        if all(ldl_pivots(block) is not None for block in blocks):
            assert all(sum(a*b for a, b in zip(row, entries) if a) == row[-1] for row in rows)
            return blocks
    return None


def ldl_factor(matrix):
    size = len(matrix)
    lower = [[Fraction(int(i == j)) for j in range(size)] for i in range(size)]
    pivots = []
    for j in range(size):
        pivot = matrix[j][j]-sum(lower[j][k]**2*pivots[k] for k in range(j))
        assert pivot >= 0
        pivots.append(pivot)
        for i in range(j+1, size):
            residual = matrix[i][j]-sum(lower[i][k]*lower[j][k]*pivots[k] for k in range(j))
            if pivot:
                lower[i][j] = residual/pivot
            else:
                assert not residual
    return {"L": [list(map(str, row[:i])) for i, row in enumerate(lower)],
            "D": list(map(str, pivots))}


def run(args):
    root, common, metadata, rows = problem(args.degree, args.orders, args.legacy,
                                           args.elementary, args.triple_cube)
    if args.faces:
        while True:
            dimension = sum(block["size"] for block in metadata)
            rows, metadata = remove_zero_rows(rows, metadata)
            rows = collapse_rank_one_faces(rows, metadata)
            if sum(block["size"] for block in metadata) == dimension:
                break
    sizes = [block["size"] for block in metadata]
    record = {"degree": args.degree, "root": root, "common_denominator_powers": common,
              "block_sizes": sizes, "equations": len(rows), "legacy": args.legacy,
              "exposed_zero_faces": args.faces, "feature_scale_decay": args.decay}
    print(json.dumps(record), flush=True)
    candidate, order, evidence = solve(rows, sizes, args.decay)
    print(json.dumps(evidence), flush=True)
    blocks = None
    if not args.no_recovery and evidence["maximum_margin"] > -1e-7:
        blocks = rationalize(rows, candidate, sizes, order)
    record.update(solver=evidence, exact_status="recovered" if blocks else "not_recovered")
    if args.output:
        args.output.write_text(json.dumps(record, indent=2)+"\n")
    if blocks and args.output:
        for meta, block in zip(metadata, blocks):
            meta["gram"] = [list(map(str, row)) for row in block]
            meta["ldl"] = ldl_factor(block)
        certificate = {"degree": args.degree, "root": root, "common_denominator_powers": common,
                       "blocks": metadata}
        args.output.with_suffix(".certificate.json").write_text(json.dumps(certificate, indent=2)+"\n")
    print(record["exact_status"], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("degree", type=int)
    parser.add_argument("orders", nargs=5, type=int)
    parser.add_argument("--decay", type=float, default=1)
    parser.add_argument("--faces", action="store_true")
    parser.add_argument("--legacy", action="store_true")
    parser.add_argument("--elementary", type=int, default=0)
    parser.add_argument("--triple-cube", type=int, default=0)
    parser.add_argument("--no-recovery", action="store_true")
    parser.add_argument("--output", type=Path)
    run(parser.parse_args())
