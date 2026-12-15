import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb

import numpy as np

from grid_kernels import compositions, orbit
from polynomial_gram import (add, exact_blocks, ldl_pivots, monomial, multiply,
                             rational_affine, scale, variables)


def shifted_defects():
    shift, t = variables(2)
    one = monomial(0, 0)
    eigenvalues = (shift, add(shift, t), add(shift, one))
    result = {}
    for word in product(range(3), repeat=5):
        key = orbit(word)[0]
        if key in result:
            continue
        entries = [eigenvalues[i] for i in key]
        h5 = add(*(multiply(*(f for f, k in zip(entries, powers) for _ in range(k)))
                   for powers in compositions(5, 5)))
        result[key] = add(h5, scale(multiply(*entries), -126))
    return result


def bernstein_coefficient(degree, i, power, complement):
    if i < power or degree - i < complement:
        return Fraction(0)
    return Fraction(comb(degree - power - complement, i - power), comb(degree, i))


def path_factors(c, s, t, k):
    if max(c, s, t) <= 1:
        return k // 2, 0
    if min(c, s, t) >= 1:
        return 0, 1
    return 0, 0


def constraints(k, r):
    shifted = shifted_defects()
    degree = 2*r + 1 + 2*(k//2)
    raw = defaultdict(list)
    sizes = []
    offset = 0
    for c in range(3):
        paths = [pair for pair in product(range(3), repeat=2) if pair != (c, c)]
        for weight in ((1, 0), (0, 1)):
            features = []
            for s, t in paths:
                a, b = path_factors(c, s, t, k)
                for j in range(r + 1):
                    # When every spectral value is 0 or t, a degree-k
                    # shift coefficient vanishes to order k at t=0.
                    if weight == (0, 1) and k % 2 and a and j == 0:
                        continue
                    features.append((s, t, a+j, b+r-j, comb(r, j)))
            sizes.append(len(features))
            for i, j in combinations_with_replacement(range(len(features)), 2):
                s, t, a, b, f = features[i]
                u, v, d, e, g = features[j]
                key, cardinality = orbit((c, s, t, v, u))
                multiplier = Fraction((2 if i != j else 1)*f*g, cardinality)
                raw[key].append((offset, multiplier, a+d+weight[0], b+e+weight[1]))
                offset += 1
    groups = []
    for key, poly in shifted.items():
        target = [poly[5-k, p] for p in range(k+1)]
        entries = raw[key]
        if not entries:
            assert not any(target)
            continue
        rows = []
        for i in range(degree+1):
            row = [weight*bernstein_coefficient(degree, i, a, b)
                   for _, weight, a, b in entries]
            rhs = sum(value*bernstein_coefficient(degree, i, p, 0)
                      for p, value in enumerate(target))
            if any(row):
                rows.append((*row, rhs))
            else:
                assert not rhs
        groups.append(([i for i, *_ in entries], rows))
    return sizes, groups


def solve(sizes, groups, iterations, margin=0):
    blocks = []
    metric = []
    for size in sizes:
        upper = np.triu_indices(size)
        blocks.append((upper, slice(len(metric), len(metric)+len(upper[0]))))
        metric.extend(np.where(upper[0] == upper[1], 1, 2))
    root = np.sqrt(metric)
    full = np.zeros(len(root))
    for indices, rows in groups:
        equations = np.array(rows, dtype=float)
        matrix, target = equations[:, :-1], equations[:, -1]
        full[indices] = np.linalg.pinv(matrix / root[indices], rcond=1e-11) @ target / root[indices]
    matrices = []
    for indices, rows in groups:
        equations = np.array(rows, dtype=float)
        matrix, target = equations[:, :-1], equations[:, -1]
        ri = root[indices]
        inverse = np.linalg.pinv(matrix / ri, rcond=1e-11) / ri[:, None]
        matrices.append((indices, matrix, target, inverse))
    scale = max(abs(full))

    def affine(vector):
        result = vector.copy()
        for indices, matrix, target, inverse in matrices:
            result[indices] += inverse @ (target/scale - matrix @ vector[indices])
        return result

    def positive(vector):
        result = vector.copy()
        minimum = float("inf")
        for upper, sl in blocks:
            size = upper[0][-1]+1
            block = np.zeros((size, size))
            block[upper] = block[upper[1], upper[0]] = vector[sl]
            eig, basis = np.linalg.eigh(block)
            minimum = min(minimum, eig[0])
            if eig[0] < margin:
                result[sl] = ((basis * np.maximum(eig, margin)) @ basis.T)[upper]
        return result, minimum

    iterate = full/scale
    best_min = -float("inf")
    for step in range(iterations+1):
        psd, _ = positive(iterate)
        part = affine(2*psd - iterate)
        delta = part - psd
        if step % 100 == 0 or step == iterations or max(abs(delta)) < 1e-11:
            point = affine(psd)
            _, minimum = positive(point)
            residual = max(max(abs(matrix @ point[indices] - target/scale))
                           for indices, matrix, target, _ in matrices)
            if minimum > best_min:
                best, best_min = point, minimum
            if minimum > 1e-8 or (max(abs(delta)) < 1e-11 and residual < 1e-9):
                break
        iterate += 1.65*delta
    return best*scale, {"iterations": step, "scaled_minimum_eigenvalue": best_min,
                        "scaled_equation_residual": residual}


def exact_recovery(point, sizes, groups):
    reduced = [(indices, *rational_affine(rows)) for indices, rows in groups]
    for bound in (10, 100, 1000, 10000, 1000000):
        values = [Fraction(float(value)).limit_denominator(bound) for value in point]
        for indices, rows, pivots in reduced:
            for row, pivot in zip(rows, pivots):
                values[indices[pivot]] = row[-1] - sum(a*values[i] for a, i, j in
                                                      zip(row, indices, range(len(indices)))
                                                      if j != pivot)
        pivots = [ldl_pivots(block) for block in exact_blocks(values, sizes)]
        if all(block is not None for block in pivots):
            for indices, rows in groups:
                assert all(sum(y*values[i] for y, i in zip(row, indices)) == row[-1]
                           for row in rows)
            return {"matrix_upper_triangles": list(map(str, values)),
                    "minimum_ldl_pivots": [str(min(block)) for block in pivots]}
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("shift_degree", type=int)
    parser.add_argument("bernstein_feature_degree", type=int)
    parser.add_argument("--iterations", type=int, default=5000)
    parser.add_argument("--margin", type=float, default=0)
    args = parser.parse_args()
    k, r = args.shift_degree, args.bernstein_feature_degree
    sizes, groups = constraints(k, r)
    candidate, evidence = solve(sizes, groups, args.iterations, args.margin)
    evidence.update({"shift_degree": k, "bernstein_feature_degree": r, "sizes": sizes})
    print({**evidence}, flush=True)
    if evidence["scaled_minimum_eigenvalue"] > -1e-8:
        evidence["exact"] = exact_recovery(candidate, sizes, groups)
    print(json.dumps(evidence, indent=2))
