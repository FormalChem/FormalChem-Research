import argparse
import json
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb

import numpy as np

from e55_three_spectrum import PATHS, WORDS, shift_polynomial, substitute
from grid_kernels import orbit
from polynomial_gram import rational_affine, exact_blocks, ldl_pivots


def features(center, endpoint, degree, order, weight, tensor, independent=False, reduced=False,
             refined=False):
    isolated = 2 if endpoint == 0 else 0

    def collapse(value):
        return value == isolated

    classes = defaultdict(list)
    for s, t in PATHS:
        if (s, t) != (center, center):
            classes[collapse(s), collapse(t)].append((s, t))
    result = []
    for coarse, members in classes.items():
        flat = coarse == (collapse(center),)*2
        shared_constant = reduced and endpoint == 0 and center == 2 and weight == 1 and not any(coarse)
        shared_constant |= (refined and center in (0, 1) and weight == 1 and coarse == (False, True))
        if shared_constant:
            result.append((members, 0, 0, order, 1))
        if flat:
            exponent = degree//2 if endpoint == 0 else 1
            shapes = [([p], exponent) for p in members]
        elif weight == 1 and independent:
            shapes = [([p], 0) for p in members]
        else:
            shapes = [(members, 0)]
            if tensor:
                if any(p[0] == 1 for p in members):
                    shapes.append(([p for p in members if p[0] == 1], 1))
                if any(p[1] == 1 for p in members):
                    shapes.append(([p for p in members if p[1] == 1], 1))
                if (1, 1) in members:
                    shapes.append(([(1, 1)], 2))
            else:
                shapes.extend(([p], 1) for p in members[1:])
        for paths, power in shapes:
            local_order = order-power if reduced and weight == 0 and not flat else order
            for i in range(local_order+1):
                if shared_constant and i == 0:
                    continue
                if (weight == 0 and i == 0 and degree % 2 and endpoint == 0
                        and coarse == (collapse(center),)*2):
                    continue
                result.append((paths, power, i, local_order-i, comb(local_order, i)))
    return result


def basis_functions(center, endpoint, degree, order, weight, width, tensor=False,
                    independent=False, reduced=False, refined=False):
    basis = features(center, endpoint, degree, order, weight, tensor, independent, reduced, refined)
    expanded = [[feature] for feature in basis]
    if refined and endpoint == 0 and center == 2 and weight == 0 and degree in (4, 5):
        coarse = next(feature for feature in basis if len(feature[0]) == 4 and feature[2] == 0)
        off_diagonal = [next(feature for feature in basis if feature[0] == [p] and feature[2] == 0)
                        for p in ((0, 1), (1, 0), (1, 1))]

        def weighted(feature, scale):
            a, b, c, d, e = feature
            return a, b, c, d, e*scale

        replace = [coarse, *off_diagonal]
        expanded = [[feature] for feature in basis if feature not in replace]
        if degree == 4:
            first, second, both = off_diagonal
            expanded.extend(([coarse, weighted(second, width), weighted(both, width)], [first, both]))
        else:
            expanded.append([coarse, *(weighted(feature, width*factor)
                                       for feature, factor in zip(off_diagonal, (1, 1, 2)))])
    return expanded


def problem(endpoint, degree, order, width, tensor, independent=False, reduced=False, refined=False):
    columns = defaultdict(dict)
    sizes = []
    feature_scales = []
    offset = 0
    for c in range(3):
        for weight in (1, 0):
            basis = basis_functions(c, endpoint, degree, order, weight, width, tensor, independent,
                                    reduced, refined)
            sizes.append(len(basis))
            for i, j in combinations_with_replacement(range(len(basis)), 2):
                feature_scales.append(width**(min(term[1] for term in basis[i]) +
                                              min(term[1] for term in basis[j])))
                for left_term, right_term in product(basis[i], basis[j]):
                    left, a, b, d, f = left_term
                    right, e, g, h, l = right_term
                    p, q = a+b+e+g+weight, d+h+1-weight
                    for (s, t), (u, v) in product(left, right):
                        key, cardinality = orbit((c, s, t, v, u))
                        mult = Fraction(f*l*(1 if i == j else 2), cardinality)
                        for power in range(q+1):
                            row = columns[key, p+power]
                            row[offset] = row.get(offset, 0) + mult*comb(q, power)*(-1)**power
                offset += 1
    target = {}
    for word in WORDS:
        key = orbit(word)[0]
        raw = shift_polynomial(key, degree)
        for i, value in enumerate(substitute(raw, endpoint, width if endpoint == 0 else -width)):
            target[key, i] = value
    rows = []
    for key in sorted(set(columns) | set(target)):
        terms, right = columns.get(key, {}), target.get(key, 0)
        row = [terms.get(i, 0) for i in range(offset)]
        if any(row) or right:
            rows.append((row, right, key[1]))
    return sizes, rows, feature_scales


def solve(sizes, rows, feature_scales, iterations, margin):
    equations = np.array([row+[rhs] for row, rhs, _ in rows], dtype=float)
    base, rhs = equations[:, :-1], equations[:, -1]
    fscale = np.array(feature_scales, dtype=float)
    base *= fscale[None, :]
    blocks = []
    metric = []
    for size in sizes:
        upper = np.triu_indices(size)
        blocks.append((upper, slice(len(metric), len(metric)+len(upper[0]))))
        metric.extend(np.where(upper[0] == upper[1], 1, 2))
    root = np.sqrt(metric)
    scales = np.maximum(np.max(abs(base), axis=1), abs(rhs))
    base, rhs = base/scales[:, None], rhs/scales
    inverse = np.linalg.pinv(base/root, rcond=1e-13)/root[:, None]

    def affine(vector):
        return vector + inverse @ (rhs-base@vector)

    def positive(vector):
        result = vector.copy()
        minimum = float("inf")
        for upper, sl in blocks:
            size = upper[0][-1]+1
            block = np.zeros((size, size))
            block[upper] = block[upper[1], upper[0]] = vector[sl]
            eig, rotation = np.linalg.eigh(block)
            minimum = min(minimum, eig[0])
            if eig[0] < margin:
                result[sl] = ((rotation * np.maximum(eig, margin)) @ rotation.T)[upper]
        return result, minimum

    iterate = affine(np.zeros(len(root)))
    residual = float(max(abs(base@iterate-rhs)))
    if residual > 1e-8:
        return None, {"affine_system": "numerically_inconsistent", "scaled_residual": residual}
    best_min = -float("inf")
    for step in range(iterations+1):
        psd, _ = positive(iterate)
        delta = affine(2*psd - iterate) - psd
        if step % 50 == 0 or step == iterations:
            vector = affine(psd)
            minimum = positive(vector)[1]
            if minimum > best_min:
                best, best_min = vector, minimum
            if best_min > max(margin/2, 1e-8):
                break
        iterate += 1.65*delta
    return best*fscale, {"iterations": step, "scaled_minimum_eigenvalue": best_min,
                         "scaled_residual": float(max(abs(base@best-rhs)))}


def interior_point(sizes, rows, feature_scales, iterations, diagnostic=False):
    import clarabel
    from scipy import sparse

    equations = np.array([row+[rhs] for row, rhs, _ in rows], dtype=float)
    scales = np.array(feature_scales, dtype=float)
    base, rhs = equations[:, :-1]*scales, equations[:, -1]
    normal = np.maximum(np.max(abs(base), axis=1), abs(rhs))
    base, rhs = base/normal[:, None], rhs/normal
    u, sigma, v = np.linalg.svd(base, full_matrices=False)
    active = sigma > 1e-12*sigma[0]
    valid = u[:, active].T @ rhs
    if max(abs(u[:, active]@valid-rhs)) > 1e-9:
        return None, {"affine_system": "numerically_inconsistent"}
    linear = sparse.csc_matrix(np.c_[v[active], np.zeros(sum(active))])
    kind = [clarabel.ZeroConeT(sum(active))]
    entries = []
    col, row = 0, 0
    for size in sizes:
        kind.append(clarabel.PSDTriangleConeT(size))
        order = {p: j+col for j, p in enumerate(combinations_with_replacement(range(size), 2))}
        for j in range(size):
            for i in range(j+1):
                entries.append((row, order[i, j], -1 if i == j else -np.sqrt(2)))
                if i == j:
                    entries.append((row, len(scales), 1))
                row += 1
        col += len(order)
    ri, ci, dat = zip(*entries)
    semidefinite = sparse.csc_matrix((dat, (ri, ci)), shape=(row, len(scales)+1))
    a = sparse.vstack((linear, semidefinite), format="csc")
    b = np.r_[valid/sigma[active], np.zeros(row)]
    q = np.r_[np.zeros(len(scales)), -1]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_threads = 1
    settings.max_iter = iterations
    settings.tol_gap_abs = 1e-10
    settings.tol_feas = 1e-10
    settings.chordal_decomposition_enable = False
    optimizer = clarabel.DefaultSolver(sparse.csc_matrix((len(q), len(q))), q, a, b, kind, settings)
    result = optimizer.solve()
    affine = np.array(result.x[:-1])
    evidence = {"status": str(result.status), "iterations": result.iterations,
                "scaled_minimum_eigenvalue": result.x[-1],
                "scaled_residual": float(max(abs(base@affine-rhs)))}
    if diagnostic:
        offset = sum(active)
        for size, block in zip(sizes, exact_blocks(affine, sizes)):
            dual = np.zeros((size, size))
            for j in range(size):
                for i in range(j+1):
                    dual[i, j] = dual[j, i] = result.z[offset]/(1 if i == j else np.sqrt(2))
                    offset += 1
            eig, vectors = np.linalg.eigh(dual)
            print("dual eig", eig[-8:], "primal eig", np.linalg.eigvalsh(block)[:8])
            for eigval, vector in zip(eig[::-1], vectors.T[::-1]):
                if eigval < 0.002:
                    break
                print("dual vector", np.round(vector, 4))
    return affine*scales, evidence


def recover(candidate, sizes, rows):
    work, pivots = rational_affine(sorted(set(tuple(row+[rhs]) for row, rhs, _ in rows)))
    for digits in (5, 6, 7, 8, 10, 12):
        entries = [Fraction(round(float(value)*10**digits), 10**digits) for value in candidate]
        for row, pivot in zip(work, pivots):
            entries[pivot] = row[-1]-sum(value*entries[j] for j, value in enumerate(row[:-1])
                                        if j != pivot and value)
        if all(ldl_pivots(block) is not None for block in exact_blocks(entries, sizes)):
            assert all(sum(a*b for a, b in zip(row, entries)) == rhs for row, rhs, _ in rows)
            return list(map(str, entries))
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("endpoint", type=int, choices=(0, 1))
    parser.add_argument("degree", type=int, choices=(3, 4, 5))
    parser.add_argument("order", type=int)
    parser.add_argument("width", type=Fraction)
    parser.add_argument("--iterations", type=int, default=8000)
    parser.add_argument("--margin", type=float, default=0)
    parser.add_argument("--tensor", action="store_true")
    parser.add_argument("--independent", action="store_true")
    parser.add_argument("--reduced", action="store_true")
    parser.add_argument("--refined", action="store_true")
    parser.add_argument("--interior-point", action="store_true")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    sizes, rows, scales = problem(args.endpoint, args.degree, args.order, args.width, args.tensor,
                                 args.independent, args.reduced, args.refined)
    if args.interior_point:
        point, evidence = interior_point(sizes, rows, scales, args.iterations, args.diagnostic)
    else:
        point, evidence = solve(sizes, rows, scales, args.iterations, args.margin)
    evidence.update({"endpoint": args.endpoint, "degree": args.degree, "order": args.order,
                     "width": str(args.width), "tensor": args.tensor, "independent": args.independent,
                     "reduced": args.reduced, "refined": args.refined,
                     "block_sizes": sizes, "equations": len(rows)})
    print(evidence, file=sys.stderr, flush=True)
    if point is not None and evidence["scaled_minimum_eigenvalue"] > 0:
        evidence["exact"] = recover(point, sizes, rows)
    print(json.dumps(evidence, indent=2))
