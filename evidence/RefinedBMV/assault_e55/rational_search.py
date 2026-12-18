import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial, lcm
from pathlib import Path

import numpy as np

from grid_search import HERE, defect_polynomial
from polynomial_gram import (
    add, compositions, exact_blocks, exposed_faces, gram_columns, ldl_pivots,
    monomial, multiply, permute, rational_affine, recover, scale, variables,
)

REVERSE = (0, 4, 3, 2, 1)
FACTORS = {
    "S": (0, 1, 2, 3, 4),
    "L": (1, 2, 3, 4),
    "E": (2, 3),
    "D": (1, 4),
    "X": (0, 2, 3),
    "Y": (0, 1, 4),
}
PRODUCTS = {
    **{key: (factor,) for key, factor in FACTORS.items()},
    "R": ((0, 1), (1, 2), (3, 4), (0, 4)),
    "T": ((0, 1, 2), (0, 3, 4)),
}


@lru_cache(maxsize=None)
def orbit_key(exponents):
    return min(word[i:] + word[:i] for word in (exponents, exponents[::-1]) for i in range(5))


def aggregate(poly):
    answer = defaultdict(int)
    for exponents, coefficient in poly.items():
        if coefficient:
            answer[orbit_key(exponents)] += coefficient
    return {p: c for p, c in answer.items() if c}


def denominator_product(factors, exponents):
    return multiply(monomial(0, 0, 0, 0, 0),
                    *(factors[indices] for indices in exponents for _ in range(exponents[indices])))


def basis(order, variant):
    x, y, z, _, _ = variables(5)
    if variant == "difference":
        y, z = add(y, scale(x, -1)), add(z, scale(x, -1))
        return [multiply(*([x] * i + [y] * j + [z] * k))
                for i, j, k in compositions(order, 3) if j + k]
    return [{(i, j, k, 0, 0): 1, (order, 0, 0, 0, 0): -1}
            for i, j, k in compositions(order, 3) if j + k]


def setup(degree, blocks, variant, root=1):
    x, *_ = variables(5)
    terms = [Counter(factor for c in block for factor in PRODUCTS[c]) for block in blocks]
    common = {}
    for local in terms:
        for indices, power in local.items():
            for i in range(5):
                rotated = tuple(sorted((j + i) % 5 for j in indices))
                common[rotated] = max(common.get(rotated, 0), power)
    factors = {indices: {tuple(int(j == i) for j in range(5)): 1 for i in indices}
               for indices in common}
    defect = {tuple(root * p for p in power): coefficient
              for power, coefficient in defect_polynomial(degree).items()}
    numerator = multiply(denominator_product(factors, common), defect)
    sizes = []
    columns = []
    symbolic = []
    for local in terms:
        total = root * degree + sum(local.values())
        left = basis(total // 2, variant)
        right = [permute(f, REVERSE) for f in left]
        remainder = {indices: power - local.get(indices, 0) for indices, power in common.items()}
        gram_weight = x if total % 2 else monomial(0, 0, 0, 0, 0)
        weight = multiply(denominator_product(factors, remainder), gram_weight)
        columns.extend(gram_columns(left, right, weight, aggregate))
        sizes.append(len(left))
        symbolic.append((left, right, weight))
    return sizes, columns, aggregate(numerator), symbolic, numerator


def laplace_setup(degree, max_orders, variant, root=1):
    # For a block with multiplier x^q, integrate the Gram form of the
    # features t^i phi_i(x,y,z) against t^(q-root*degree-1) exp(-t*S) dt.
    # Mixed feature orders i,j produce the factor (p-1)! / S^p.
    x, y, z, v, u = variables(5)
    unit = monomial(0, 0, 0, 0, 0)
    total_sum = add(x, y, z, v, u)
    orders = [((root * degree - q) // 2 + 1, high, q)
              for q, high in enumerate(max_orders) if high]
    common = max(2 * high + q - root * degree for _, high, q in orders)
    sum_powers = [multiply(unit, *([total_sum] * p)) for p in range(common + 1)]
    defect = {tuple(root * p for p in power): coefficient
              for power, coefficient in defect_polynomial(degree).items()}
    numerator = multiply(sum_powers[common], defect)
    columns, sizes, raw_columns = [], [], []
    for low, high, q in orders:
        features = [(order, f) for order in range(low, high + 1) for f in basis(order, variant)]
        sizes.append(len(features))
        weighted = {
            p: scale(multiply(sum_powers[common - p], *([x] * q)), factorial(p - 1))
            for p in range(2 * low + q - root * degree, 2 * high + q - root * degree + 1)
        }
        for (i, f), (j, g) in combinations_with_replacement(features, 2):
            if f == g:
                tensor = multiply(f, permute(g, REVERSE))
            else:
                tensor = add(multiply(f, permute(g, REVERSE)), multiply(g, permute(f, REVERSE)))
            raw = multiply(tensor, weighted[i + j + q - root * degree])
            raw_columns.append(raw)
            columns.append(aggregate(raw))
    return sizes, columns, aggregate(numerator), raw_columns, numerator


def equations(columns, target):
    keys = sorted(set(target).union(*(column.keys() for column in columns)))
    return [tuple(c.get(key, 0) for c in columns) + (target.get(key, 0),) for key in keys]


def solver(sizes, array, iterations, *, reduce=True):
    import clarabel
    from scipy import linalg, sparse

    base, rhs = array[:, :-1], array[:, -1]
    entry_scale = 1 / np.maximum(np.max(abs(base), axis=0), 1) ** 0.5
    base_scaled = base * entry_scale[None, :]
    scale_rows = np.maximum(np.max(abs(base_scaled), axis=1), abs(rhs))
    nonzero = scale_rows != 0
    base_scaled = base_scaled[nonzero] / scale_rows[nonzero, None]
    rhs_scaled = rhs[nonzero] / scale_rows[nonzero]
    if reduce:
        u, sigma, v = linalg.svd(base_scaled, full_matrices=False, lapack_driver="gesdd")
        active = sigma > 5e-13 * sigma[0]
        valid = u[:, active].T @ rhs_scaled
        consistency = float(max(abs(u[:, active] @ valid - rhs_scaled)))
        if consistency > 1e-9:
            return None, {"status": "numerical_affine_inconsistency", "residual": consistency}
        linear = v[active]
        target = valid / sigma[active]
    else:
        linear, target = base_scaled, rhs_scaled
    width = base.shape[1]
    row_idx, col_idx, data = [], [], []
    offset = 0
    row = 0
    for size in sizes:
        order = {p: offset + j for j, p in enumerate(combinations_with_replacement(range(size), 2))}
        for j in range(size):
            for i in range(j + 1):
                index = order[i, j]
                row_idx.append(row)
                col_idx.append(index)
                data.append(-entry_scale[index] * (1 if i == j else np.sqrt(2)))
                if i == j:
                    row_idx.append(row)
                    col_idx.append(width)
                    data.append(1)
                row += 1
        offset += len(order)
    cone = sparse.csc_matrix((data, (row_idx, col_idx)), shape=(row, width + 1))
    objective = np.r_[np.zeros(width), -1]
    constraints = sparse.vstack((sparse.csc_matrix(np.c_[linear, np.zeros(len(target))]), cone), format="csc")
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_threads = 1
    settings.max_iter = iterations
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-11
    settings.chordal_decomposition_enable = False
    kinds = [clarabel.ZeroConeT(len(target))] + [clarabel.PSDTriangleConeT(s) for s in sizes]
    result = clarabel.DefaultSolver(sparse.csc_matrix((width + 1, width + 1)), objective,
                                    constraints, np.r_[target, np.zeros(row)], kinds, settings).solve()
    point_scaled = np.array(result.x[:-1])
    point_scaled += linear.T @ (target - linear @ point_scaled) if reduce else 0
    point = point_scaled * entry_scale
    evidence = {
        "status": str(result.status),
        "iterations": result.iterations,
        "affine_rank": len(target),
        "coefficient_residual": float(max(abs(base @ point - rhs))),
        "scaled_residual": float(max(abs(base_scaled @ point_scaled - rhs_scaled))),
        "minimum_eigenvalue": min(float(np.linalg.eigvalsh(g)[0]) for g in exact_blocks(point, sizes)),
        "margin": float(result.x[-1]),
    }
    return point, evidence


def projection_solver(sizes, array, iterations):
    from scipy import linalg

    base, rhs = array[:, :-1], array[:, -1]
    blocks = []
    rescale = []
    metric = []
    for size in sizes:
        upper = np.triu_indices(size)
        width = len(upper[0])
        indices = slice(len(metric), len(metric) + width)
        norms = np.maximum(np.max(abs(base[:, indices]), axis=0), 1)
        feature_norm = norms[upper[0] == upper[1]] ** -0.5
        rescale.extend(feature_norm[upper[0]] * feature_norm[upper[1]])
        metric.extend(np.where(upper[0] == upper[1], 1.0, np.sqrt(2)))
        blocks.append((upper, indices))
    metric = np.array(metric)
    scaling = np.array(rescale) / metric
    normalized = base * scaling
    normalizer = np.maximum(np.max(abs(normalized), axis=1), abs(rhs))
    active = normalizer != 0
    normalized = normalized[active] / normalizer[active, None]
    normalized_rhs = rhs[active] / normalizer[active]
    u, singular_values, vt = linalg.svd(normalized, full_matrices=False)
    active_rank = singular_values > 1e-13 * singular_values[0]
    projected = u[:, active_rank].T @ normalized_rhs
    residual = np.max(abs(u[:, active_rank] @ projected - normalized_rhs))
    if residual > 1e-9:
        return None, {"status": "numerical_affine_inconsistency", "residual": float(residual)}
    linear = vt[active_rank]
    target = projected / singular_values[active_rank]

    def affine(vector):
        return vector + linear.T @ (target - linear @ vector)

    def positive(vector):
        result = vector.copy()
        minimum = np.inf
        for upper, indices in blocks:
            matrix = np.zeros((upper[0][-1] + 1,) * 2)
            matrix[upper] = matrix[upper[1], upper[0]] = vector[indices] / metric[indices]
            eigenvalues, directions = np.linalg.eigh(matrix)
            minimum = min(minimum, eigenvalues[0])
            if eigenvalues[0] < 0:
                projected_psd = (directions * np.maximum(eigenvalues, 0)) @ directions.T
                result[indices] = projected_psd[upper] * metric[indices]
        return result, minimum

    current = affine(np.zeros(len(metric)))
    best_minimum = -np.inf
    for i in range(iterations + 1):
        psd, _ = positive(current)
        if not i % 25 or i == iterations:
            corrected = affine(psd)
            _, minimum = positive(corrected)
            if minimum > best_minimum:
                best = corrected
                best_minimum = minimum
            if best_minimum > 1e-10:
                break
        current += 1.6 * (affine(2 * psd - current) - psd)
    point = scaling * best
    return point, {
        "status": "projection", "iterations": i, "affine_rank": int(sum(active_rank)),
        "coefficient_residual": float(max(abs(base @ point - rhs))),
        "scaled_residual": float(max(abs(normalized @ best - normalized_rhs))),
        "minimum_eigenvalue": min(float(np.linalg.eigvalsh(g)[0]) for g in exact_blocks(point, sizes)),
        "congruence_scaled_minimum_eigenvalue": float(best_minimum),
    }


def verify(certificate):
    degree, blocks, variant = (certificate[key] for key in ("degree", "blocks", "basis"))
    root = certificate.get("root", 1)
    mixed = certificate.get("laplace_orders")
    if mixed:
        sizes, columns, target, symbolic, numerator = laplace_setup(degree, mixed, variant, root)
    else:
        sizes, columns, target, symbolic, numerator = setup(degree, blocks, variant, root)
    matrices = certificate["gram_matrices"]
    assert [len(g) for g in matrices] == sizes
    matrices = [[[Fraction(value) for value in row] for row in gram] for gram in matrices]
    for gram in matrices:
        assert all(len(row) == len(gram) for row in gram)
        assert all(gram[i][j] == gram[j][i] for i, j in combinations_with_replacement(range(len(gram)), 2))
    pivots = [ldl_pivots(g) for g in matrices]
    assert all(p is not None for p in pivots)
    packed = [g[i][j] for g in matrices for i, j in combinations_with_replacement(range(len(g)), 2)]
    for row in equations(columns, target):
        assert sum(a * b for a, b in zip(row, packed)) == row[-1]
    # Build the unsymmetrized polynomial independently of the orbit equations.
    local = defaultdict(Fraction)
    if mixed:
        for column, gram_entry in zip(symbolic, packed):
            for power, value in column.items():
                local[power] += gram_entry * value
    else:
        for (left, right, weight), g in zip(symbolic, matrices):
            for i, feature in enumerate(left):
                for j, reflected in enumerate(right):
                    if g[i][j]:
                        for power, value in multiply(feature, reflected, weight).items():
                            local[power] += g[i][j] * value
    cyclic = add(*(permute(local, tuple((i + j) % 5 for i in range(5))) for j in range(5)))
    max_degree = max(map(sum, numerator))
    assert set(cyclic) | set(numerator)
    denominator = lcm(*(v.denominator for v in cyclic.values()))
    left = {p: int(c * denominator) for p, c in cyclic.items() if c}
    right = {p: int(5 * c * denominator) for p, c in numerator.items() if c}
    grid = [tuple(x ** power for power in range(max_degree + 1)) for x in range(max_degree + 1)]
    counts = check_tensor(left, right, grid, 5)
    return {
        "verified": True, "degree": degree, "blocks": blocks,
        "coefficient_residual": "0", "positive_ldl_pivots": [sum(x > 0 for x in p) for p in pivots],
        "cleared_total_degree": max_degree, "tensor_grid_points_per_coordinate": max_degree + 1,
        "tensor_grid_equalities": counts,
    }


def evaluate_coordinate(poly, powers):
    evaluated = defaultdict(int)
    for exponent, coefficient in poly.items():
        evaluated[exponent[1:]] += coefficient * powers[exponent[0]]
    return {p: c for p, c in evaluated.items() if c}


def check_tensor(left, right, grid, dimensions):
    if dimensions == 0:
        assert left.get((), 0) == right.get((), 0)
        return 1
    if not left and not right:
        return len(grid) ** dimensions
    return sum(check_tensor(evaluate_coordinate(left, powers), evaluate_coordinate(right, powers),
                            grid, dimensions - 1) for powers in grid)


def exposed_null_rows(rows, point, sizes):
    affine, pivots = rational_affine(rows)
    width = len(point)
    added = []
    offset = 0
    for g, size in zip(exact_blocks(point, sizes), sizes):
        pairs = list(combinations_with_replacement(range(size), 2))
        eigenvalues, eigenvectors = np.linalg.eigh(g)
        for eigenvalue, vector in zip(eigenvalues, eigenvectors.T):
            if abs(eigenvalue) > 1e-7:
                break
            normalizer = vector[np.argmax(abs(vector))]
            q = [Fraction(float(v / normalizer)).limit_denominator(32) for v in vector]
            quadratic = [0] * (width + 1)
            for j, (s, t) in enumerate(pairs, offset):
                quadratic[j] = q[s] * q[t] * (1 if s == t else 2)
            for row, pivot in zip(affine, pivots):
                if quadratic[pivot]:
                    quadratic = [a - quadratic[pivot] * b for a, b in zip(quadratic, row)]
            if not any(quadratic):
                for i in range(size):
                    condition = [0] * (width + 1)
                    for j, (s, t) in enumerate(pairs, offset):
                        condition[j] = q[t] if s == i else q[s] if t == i else 0
                    added.append(tuple(condition))
        offset += len(pairs)
    return rows + added, len(added)


def run(degree, blocks, variant, root, iterations, faces, output, laplace_orders, project):
    if laplace_orders:
        sizes, columns, target, _, numerator = laplace_setup(degree, laplace_orders, variant, root)
    else:
        sizes, columns, target, _, numerator = setup(degree, blocks, variant, root)
    rows = equations(columns, target)
    metadata = {
        "degree": degree, "blocks": blocks, "basis": variant, "sizes": sizes,
        "equations": len(rows), "cleared_total_degree": max(map(sum, numerator)),
        "face_reduction": faces, "root": root, "laplace_orders": laplace_orders,
    }
    print(json.dumps(metadata), flush=True)
    if faces:
        try:
            rows = exposed_faces(rows, sizes)
        except ArithmeticError:
            print(json.dumps({"status": "exact_affine_inconsistency_after_faces"}))
            return
    solve = projection_solver if project else solver
    point, evidence = solve(sizes, np.array(rows, dtype=float), iterations)
    print(json.dumps(evidence), flush=True)
    if point is not None and evidence["scaled_residual"] < 1e-9 and evidence["minimum_eigenvalue"] > -1e-8:
        if faces and evidence["minimum_eigenvalue"] <= 1e-7:
            rows, added = exposed_null_rows(rows, point, sizes)
            print(json.dumps({"additional_exact_exposed_null_equations": added}), flush=True)
        exact = recover(rows, point, sizes)
        if exact is not None:
            matrices, _ = exact
            certificate = {**metadata, "gram_matrices": [[[str(x) for x in row] for row in g] for g in matrices]}
            print(json.dumps(verify(certificate)), flush=True)
            if output:
                output.write_text(json.dumps(certificate, indent=2) + "\n")
        else:
            print(json.dumps({"status": "rational_recovery_failed"}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--degree", type=int, choices=(2, 3, 4, 5))
    parser.add_argument("--blocks", default="P",
                        help="Comma separated denominator symbols, P for polynomial, repeated symbols for powers")
    parser.add_argument("--basis", choices=("monomial", "difference"), default="monomial")
    parser.add_argument("--iterations", type=int, default=120)
    parser.add_argument("--faces", action="store_true")
    parser.add_argument("--root", type=int, choices=(1, 2, 3), default=1)
    parser.add_argument("--laplace-orders", nargs="+", type=int)
    parser.add_argument("--project", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify(json.loads(args.verify.read_text())), indent=2))
    else:
        run(args.degree, tuple(b.replace("P", "") for b in args.blocks.split(",")), args.basis,
            args.root, args.iterations, args.faces, args.output, args.laplace_orders, args.project)
