import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from math import comb
from pathlib import Path

from flint import fmpq, fmpq_mat, fmpq_poly

import numpy as np

from endpoint import cell_system, solve
from exact import pivot_signs
from search import exact_blocks, triangle

P = fmpq_poly
T = P([0, 1])


def exact(value):
    return fmpq(str(value))


def interpolate(values):
    result = P()
    for j, value in enumerate(values):
        if not value:
            continue
        basis = P([1])
        for k in range(len(values)):
            if j != k:
                basis *= (T - k) / (j - k)
        result += exact(value) * basis
    return result


def quotient(numerator, denominator):
    result, remainder = divmod(numerator, denominator)
    assert not remainder
    return result


def symbolic_system(vertices, degree, reverse):
    def slice_at(t):
        x, y = ((1-t) * a + t * b for a, b in zip(*vertices[:2]))
        origin, end = (vertices[2], (x, y)) if reverse else ((x, y), vertices[2])
        return cell_system((origin, origin, end), degree, 0, 0, "faces", True, False)

    samples = [Fraction(i, 7) for i in range(8)]
    systems = [slice_at(t) for t in samples]
    assert all(item is not None for item in systems)
    blocks, rows, scales = systems[0]
    y = [v[1] for v in vertices[:2]]
    base = P([1]) if reverse else P(list(map(exact, [y[0], y[1] - y[0]])))
    base_values = [Fraction(str(base(exact(t)))) for t in samples]
    for other_blocks, other_rows, other_scales in systems[1:]:
        assert len(other_rows) == len(rows) and len(other_scales) == len(scales)
        assert [len(b) for _, _, b in other_blocks] == [len(b) for _, _, b in blocks]
    equations = []
    for i in range(len(rows)):
        sampled = [item[1][i] for item in systems]
        coefficients = defaultdict(list)
        for j in set().union(*(row.keys() for row, _ in sampled)):
            coefficients[j] = [row.get(j, 0) * y*y for (row, _), y in zip(sampled, base_values)]
        polynomial_row = {j: interpolate(values[:3]) for j, values in coefficients.items()}
        for j, polynomial in polynomial_row.items():
            assert all(polynomial(k) == exact(value) for k, value in enumerate(coefficients[j]))
        rhs = interpolate([value * y*y for (_, value), y in zip(sampled, base_values)])
        equations.append(({j: p for j, p in polynomial_row.items() if p}, rhs))

    features = []
    for i, (center, weight, basis) in enumerate(blocks):
        packed = []
        for j, (terms, _) in enumerate(basis):
            shape = []
            for k, (power, paths, _) in enumerate(terms):
                coefficients = []
                for source, _, _ in systems:
                    a, p, value = source[i][2][j][0][k]
                    assert a == power and p == paths
                    coefficients.append(value)
                numerator = interpolate([c * y for c, y in zip(coefficients[:2], base_values[:2])])
                assert all(numerator(n) == exact(value * y)
                           for n, (value, y) in enumerate(zip(coefficients, base_values)))
                shape.append((power, paths, list(map(str, numerator(7*T)))))
            packed.append(shape)
        features.append((center, weight, packed))
    variable = 7*T
    return (features, [({j: p(variable) for j, p in row.items()}, rhs(variable))
                       for row, rhs in equations], scales, base)


def connected_rows(equations):
    by_column = defaultdict(list)
    for index, (row, _) in enumerate(equations):
        for column in row:
            by_column[column].append(index)
    todo = set(range(len(equations)))
    while todo:
        pending = [todo.pop()]
        component, columns = [], set()
        while pending:
            i = pending.pop()
            component.append(i)
            for column in equations[i][0]:
                if column in columns:
                    continue
                columns.add(column)
                for neighbor in by_column[column]:
                    if neighbor in todo:
                        todo.remove(neighbor)
                        pending.append(neighbor)
        yield component, columns


def pivots(matrix):
    reduced, rank = matrix.rref()
    return [next(j for j in range(matrix.ncols()) if reduced[i, j]) for i in range(rank)]


def bareiss(matrix):
    n = len(matrix)
    divisor = P([1])
    for i in range(n - 1):
        if not matrix[i][i]:
            j = next(j for j in range(i+1, n) if matrix[j][i])
            matrix[i], matrix[j] = matrix[j], matrix[i]
        pivot = matrix[i][i]
        for j in range(i+1, n):
            cross = matrix[j][i]
            for k in range(i+1, n+1):
                matrix[j][k] = quotient(pivot * matrix[j][k] - cross * matrix[i][k], divisor)
            matrix[j][i] = P()
        divisor = pivot
    denominator = matrix[-1][-2]
    numerator = [P() for _ in matrix]
    for i in range(n-1, -1, -1):
        remainder = denominator * matrix[i][-1] - sum(
            (matrix[i][k] * numerator[k] for k in range(i+1, n)), P())
        numerator[i] = quotient(remainder, matrix[i][i])
    common = denominator
    for p in numerator:
        common = common.gcd(p)
    return quotient(denominator, common), [quotient(p, common) for p in numerator]


def repair(equations, scales, linear):
    def coefficient(i, j):
        return equations[i][0].get(j, P())

    denominator = P([1])
    corrections = {}
    reference = fmpq(1, 2)
    for indices, columns in connected_rows(equations):
        diff = [equations[i][1] - sum((v * linear[j] for j, v in equations[i][0].items()), P())
                for i in indices]
        if not any(diff):
            continue
        order = sorted(columns, key=lambda col: (-scales[col], col))
        numeric = fmpq_mat([[coefficient(i, j)(reference) for j in order] for i in indices])
        selected_columns = pivots(numeric)
        selected_rows = pivots(fmpq_mat([[numeric[i, j] for i in range(len(indices))]
                                         for j in selected_columns]))
        chosen = [order[j] for j in selected_columns]
        matrix = [[coefficient(indices[i], j) for j in chosen] + [diff[i]] for i in selected_rows]
        if not matrix:
            return None
        divisor, numerator = bareiss(matrix)
        for index, residual in zip(indices, diff):
            match = sum((coefficient(index, j) * p for j, p in zip(chosen, numerator)), P())
            if match != divisor * residual:
                return None
        denominator = quotient(denominator * divisor, denominator.gcd(divisor))
        corrections.update({j: (p, divisor) for j, p in zip(chosen, numerator)})
    numerators = [p * denominator for p in linear]
    for i, (p, divisor) in corrections.items():
        numerators[i] += p * quotient(denominator, divisor)
    return denominator, numerators


def bernstein(polynomial, left, right, order):
    shifted = polynomial(P([left, right-left]))
    return [sum((shifted[k] * comb(j, k) / comb(order, k) for k in range(j + 1)), fmpq(0))
            for j in range(order + 1)]


def psd_intervals(numerators, denominator, sizes, depth):
    order = max(denominator.degree(), *(p.degree() for p in numerators))
    stack = [(fmpq(0), fmpq(1), 0)]
    covered = []
    while stack:
        left, right, level = stack.pop()
        positive = all(value > 0 for value in bernstein(denominator, left, right, order))
        if positive:
            vectors = zip(*(bernstein(p, left, right, order) for p in numerators))
            positive = all(pivot_signs(matrix) is not None for vector in vectors
                           for matrix in exact_blocks(vector, sizes))
        if positive:
            covered.append([str(left), str(right)])
        elif level == depth:
            return None, [str(left), str(right)]
        else:
            mid = (left+right)/2
            stack.extend([(mid, right, level+1), (left, mid, level+1)])
    return covered, None


def construct(vertices, zero, one, depth, degree, reverse):
    shapes, equations, scales, base = symbolic_system(vertices, degree, reverse)
    linear = [P([a, b - a]) for a, b in zip(map(exact, zero["packed"]), map(exact, one["packed"]), strict=True)]
    result = repair(equations, scales, linear)
    if result is None:
        return None, {"status": "symbolic_affine_pivots_unresolved"}
    denominator, numerators = result
    scale = denominator(fmpq(1, 2))
    assert scale
    denominator, numerators = denominator / scale, [p / scale for p in numerators]
    sizes = [len(b) for _, _, b in shapes]
    intervals, failed = psd_intervals(numerators, denominator, sizes, depth)
    if intervals is None:
        return None, {"status": "bernstein_psd_unresolved", "interval": failed,
                      "numerator_degree": max(p.degree() for p in numerators)}
    return {"blocks": shapes, "denominator": list(map(str, denominator * base * base)),
            "packed_numerators": [list(map(str, p)) for p in numerators],
            "tangent_intervals": intervals}, {"status": "exact_feasible",
                                             "tangent_intervals": intervals}


def adaptive(path, permutation, records, depth, gram_depth, degree=5, reverse=False,
             boundaries=(Fraction(0), Fraction(1))):
    vertices = tuple(triangle(path)[i] for i in permutation)
    points = {Fraction(r["tangent"], degree): r for r in records}

    def edge(t):
        return tuple((1 - t) * a + t * b for a, b in zip(*vertices[:2]))

    def anchor(t):
        if t in points:
            return points[t]
        warm = None
        if points:
            nearby = points[min(points, key=lambda p: abs(t-p))]
            warm = np.array([float(Fraction(x)) for x in nearby["packed"]])
        origin, end = (vertices[2], edge(t)) if reverse else (edge(t), vertices[2])
        proof, outcome = solve((origin, origin, end), degree, 0, 0, "faces", 100, False, True, False, warm)
        if proof is not None and warm is not None and outcome.get("min_eigenvalue", 1) < 1e-4:
            stronger, resolved = solve((origin, origin, end), degree, 0, 0, "faces", 100, False, True, False)
            if stronger is not None and resolved["min_eigenvalue"] > outcome["min_eigenvalue"]:
                proof, outcome = stronger, resolved
        print(json.dumps({"path": path, "anchor": str(t), **outcome}), flush=True)
        if proof is not None:
            points[t] = proof
        return proof

    intervals = []
    todo = [(*boundaries, 0)]
    while todo:
        left, right, step = todo.pop()
        zero, one = anchor(left), anchor(right)
        if zero is None or one is None:
            return None, {"status": "anchor_unresolved", "interval": [str(left), str(right)]}
        family, evidence = construct((edge(left), edge(right), vertices[2]), zero, one, gram_depth, degree, reverse)
        print(json.dumps({"path": path, "family_interval": [str(left), str(right)], **evidence}), flush=True)
        if family is not None:
            intervals.append({"interval": [str(left), str(right)], **family})
        elif step < depth:
            middle = (left + right) / 2
            todo.extend([(middle, right, step+1), (left, middle, step+1)])
        else:
            return None, evidence
    return {"path": path, "degree": degree, "permutation": permutation,
            "reverse": reverse, "angular_interval": list(map(str, boundaries)), "families": intervals}, {"status": "exact_feasible", "families": len(intervals)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--path", required=True)
    parser.add_argument("--permutation", default="012")
    parser.add_argument("--degree", type=int, choices=(3, 5), default=5)
    parser.add_argument("--reverse", action="store_true")
    parser.add_argument("--angular-interval", type=Fraction, nargs=2, default=(Fraction(0), Fraction(1)))
    parser.add_argument("--input", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--gram-depth", type=int, default=3)
    args = parser.parse_args()
    path = tuple(map(int, args.path))
    permutation = tuple(map(int, args.permutation))
    records = [] if args.input is None else [
        item for line in args.input.read_text().splitlines()
        if (item := json.loads(line))["degree"] == args.degree and tuple(item["path"]) == path
        and item["tangent"] in (0, args.degree) and tuple(item["permutation"]) == permutation]
    certificate, evidence = adaptive(path, permutation, records, args.depth, args.gram_depth, args.degree,
                                     args.reverse, tuple(args.angular_interval))
    if certificate:
        with args.output.open("a") as handle:
            handle.write(json.dumps(certificate, separators=(",", ":")) + "\n")
    print(json.dumps({"path": path, **evidence}), flush=True)


if __name__ == "__main__":
    main()
