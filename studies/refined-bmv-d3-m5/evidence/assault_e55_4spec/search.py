import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product
import json
from math import comb, lcm, sqrt
from pathlib import Path
import sys

import clarabel
from flint import ctx, fmpq_mat, nmod_mat
import numpy as np
from scipy import sparse

from exact import pivot_signs

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / name) for name in ("assault_e55", "frontier_beyond", "kernel_general")]
from polynomial_gram import compositions, exact_blocks
from triangle_gram import targets_for
from triangle_search import ORBITS, orbit, subdivide

ctx.threads = 1
DEGREES = (3, 5)
ROOT = tuple(tuple(map(Q, v)) for v in ((0, 0), (0, 1), (1, 1)))
PATHS = tuple(product(range(4), repeat=2))
CYCLE = {word: orbit(word) for word in product(range(4), repeat=5)}


def triangle(path):
    vertices = ROOT
    for index in path:
        vertices = subdivide(vertices)[index]
    return vertices


def parents(taken, path=()):
    if path in taken:
        return
    if not any(other[:len(path)] == path for other in taken):
        yield path
        return
    for index in range(4):
        yield from parents(taken, (*path, index))


def old_paths():
    old = HERE.parent / "assault_e55" / "triangle_adaptive.jsonl"
    v2 = HERE.parent / "assault_e55_v2" / "triangle_certificates.json"
    with old.open() as data:
        base = [row for line in data if (row := json.loads(line))["status"] == "exact_feasible"]
    return {tuple(row["subdivision_path"]) for row in [*base, *json.loads(v2.read_text())]}


def exponent(*args):
    return tuple(map(sum, zip(*args)))


def label_map(vertices, powers):
    active = [(0, x, y, 1) for (x, y), power in zip(vertices, powers) if power]
    profiles = list(zip(*active))
    return tuple(profiles.index(profile) for profile in profiles) if active else (0, 0, 0, 0)


def features(vertices, degree, elevation, targets, mode):
    total = degree + elevation
    for center, weight in product(range(4), product((0, 1), repeat=3)):
        remaining = total - sum(weight)
        if remaining < 0 or remaining % 2:
            continue
        basis = []
        for power in compositions(remaining // 2, 3):
            diagonal = exponent(power, power, weight)
            grouping = label_map(vertices, diagonal)
            groups = defaultdict(list)
            for s, t in PATHS:
                value = targets[tuple(sorted((center, s, t, t, s)))].get(diagonal, 0)
                if value > 0:
                    gs, gt = (s, t) if mode == "plain" else (grouping[s], grouping[t])
                    groups[gs, gt].append(((s, t), value))
            for group in groups.values():
                norm = max(value for _, value in group)
                basis.append((power, tuple(p for p, _ in group), norm))
        if basis:
            yield center, weight, basis


def equations(vertices, degree, elevation, mode):
    targets = targets_for(degree, elevation, vertices)
    rhs = {(power, word): targets[tuple(sorted(word))].get(power, 0)
           for power in compositions(degree + elevation, 3) for word in ORBITS}
    blocks = list(features(vertices, degree, elevation, targets, mode))
    rows = defaultdict(dict)
    scales = []
    for center, weight, basis in blocks:
        for i, j in combinations_with_replacement(range(len(basis)), 2):
            a, left, na = basis[i]
            b, right, nb = basis[j]
            col = len(scales)
            scales.append(sqrt(float(na)) * sqrt(float(nb)))
            power = exponent(a, b, weight)
            # Use the orbit sum rather than average to keep the linear map integral.
            for (s, t), (u, v) in product(left, right):
                word, count = CYCLE[center, s, t, v, u]
                row = rows[power, word]
                row[col] = row.get(col, 0) + (1 if i == j else 2)
    if any(value and key not in rows for key, value in rhs.items()):
        return None, "missing_nonzero_coefficients"
    system = [(row, rhs[power, word] * CYCLE[word][1])
              for (power, word), row in sorted(rows.items())]
    return (blocks, system, np.array(scales)), None


def affine_system(system, entry_scales):
    indices, values, targets = [], [], []
    indptr = [0]
    for row, rhs in system:
        weights = [coefficient * entry_scales[column] for column, coefficient in row.items()]
        normalizer = max(sum(abs(value) for value in weights), abs(float(rhs)))
        indices.extend(row)
        values.extend(value / normalizer for value in weights)
        targets.append(float(rhs) / normalizer)
        indptr.append(len(indices))
    matrix = sparse.csc_matrix(sparse.csr_matrix(
        (values, indices, indptr), shape=(len(system), len(entry_scales))))
    return matrix, np.array(targets)


def cone_system(sizes, width):
    order, diagonal = [], []
    start = 0
    for size in sizes:
        packed = {ij: index + start for index, ij in
                  enumerate(combinations_with_replacement(range(size), 2))}
        for j in range(size):
            for i in range(j + 1):
                order.append(packed[i, j])
                if i == j:
                    diagonal.append(len(order) - 1)
        start += size * (size + 1) // 2
    weight = np.full(width, -sqrt(2))
    weight[diagonal] = -1
    return sparse.csc_matrix(
        (np.r_[weight, np.ones(len(diagonal))],
         (np.r_[np.arange(width), diagonal], np.r_[order, np.full(len(diagonal), width)])),
        shape=(width, width + 1))


def row_components(system):
    by_col = defaultdict(list)
    for i, (row, _) in enumerate(system):
        for j in row:
            by_col[j].append(i)
    todo = set(range(len(system)))
    while todo:
        pending = [todo.pop()]
        columns, rows = set(), []
        while pending:
            i = pending.pop()
            rows.append(i)
            for j in system[i][0]:
                if j in columns:
                    continue
                columns.add(j)
                for k in by_col[j]:
                    if k in todo:
                        todo.remove(k)
                        pending.append(k)
        yield rows, columns


def independent_equations(system):
    selected = []
    for rows, columns in row_components(system):
        matrix = fmpq_mat([[str(system[i][0].get(j, 0)) for i in rows] for j in sorted(columns)])
        reduced, rank = matrix.rref()
        for i in range(rank):
            pivot = next(j for j in range(len(rows)) if reduced[i, j])
            selected.append(rows[pivot])
    return [system[i] for i in sorted(selected)]


def optimize(sizes, system, scales, iterations, diagnostic=None):
    linear, target = affine_system(system, scales)
    width = len(scales)
    cone = cone_system(sizes, width)
    affine = sparse.hstack((linear, sparse.csc_matrix((len(target), 1))), format="csc")
    options = clarabel.DefaultSettings()
    options.verbose = False
    options.max_threads = 1
    options.max_iter = iterations
    options.chordal_decomposition_enable = False
    options.tol_feas = 1e-11
    options.tol_gap_abs = 1e-10
    options.tol_gap_rel = 1e-10
    solver = clarabel.DefaultSolver(
        sparse.csc_matrix((width + 1, width + 1)), np.r_[np.zeros(width), -1],
        sparse.vstack((affine, cone), format="csc"), np.r_[target, np.zeros(width)],
        [clarabel.ZeroConeT(len(target)), *[clarabel.PSDTriangleConeT(n) for n in sizes]],
        options,
    )
    result = solver.solve()
    point = np.array(result.x[:-1])
    if diagnostic is not None:
        for (center, weight, basis), matrix in zip(diagnostic, exact_blocks(point, sizes)):
            eigenvalues, vectors = np.linalg.eigh(matrix)
            print(center, weight, eigenvalues[:7], flush=True)
            for index, value in enumerate(eigenvalues):
                if value > 3e-6:
                    break
                print([(row[0], round(float(coefficient), 5))
                       for row, coefficient in zip(basis, vectors[:, index]) if abs(coefficient) > .035],
                      flush=True)
    return point * scales, {
        "solver": str(result.status),
        "margin": result.x[-1],
        "min_eigenvalue": min(float(np.linalg.eigvalsh(g)[0]) for g in exact_blocks(point, sizes)),
        "solver_threads": solver.get_info().linsolver.threads,
    }


def projected(sizes, system, scales, iterations, margin=1e-5, warm=None, orthogonal=False):
    linear, target = affine_system(system, scales)
    metric = np.concatenate([np.where(np.triu_indices(size)[0] ==
                                         np.triu_indices(size)[1], 1., sqrt(2.)) for size in sizes])
    linear = linear @ sparse.diags(1 / metric)
    if orthogonal:
        from scipy.linalg import svd
        slices = []
        for active, variables in row_components(system):
            columns = np.array(sorted(variables))
            sub = linear[active, :][:, columns].toarray()
            u, singular, v = svd(sub, full_matrices=False, check_finite=False)
            good = singular > 1e-13 * singular[0]
            slices.append((columns, v[good].copy(), (u[:, good].T @ target[active]) / singular[good]))

        def affine(point):
            result = point.copy()
            for columns, modes, coordinates in slices:
                result[columns] += modes.T @ (coordinates - modes @ point[columns])
            return result
    else:
        values, indices, columns = [], [], []
        for component, _ in row_components(system):
            sub = linear[component, :]
            inverse = np.linalg.pinv((sub @ sub.T).toarray(), hermitian=True, rcond=5e-14)
            values.extend(inverse.ravel())
            indices.extend(np.repeat(component, len(component)))
            columns.extend(np.tile(component, len(component)))
        inverse = sparse.csr_matrix((values, (indices, columns)), shape=(len(system), len(system)))
        base = linear.T.tocsr()

        def affine(point):
            return point + base @ (inverse @ (target - linear @ point))

    from itertools import accumulate
    cuts = [0, *accumulate(n * (n + 1) // 2 for n in sizes)]
    blocks = [(np.triu_indices(n), slice(a, b), n)
              for n, a, b in zip(sizes, cuts, cuts[1:])]

    def positive(point, floor):
        result = point.copy()
        minimum = float("inf")
        for (i, j), sl, n in blocks:
            matrix = np.empty((n, n))
            matrix[i, j] = matrix[j, i] = point[sl] / metric[sl]
            eigenvalues, basis = np.linalg.eigh(matrix)
            minimum = min(minimum, eigenvalues[0])
            if eigenvalues[0] < floor:
                result[sl] = ((basis * np.maximum(eigenvalues, floor)) @ basis.T)[i, j] * metric[sl]
        return result, minimum

    point = affine(np.zeros(len(scales)) if warm is None else warm / scales * metric)
    residual = max(abs(linear @ point - target))
    best = point
    best_minimum = -float("inf")
    for iteration in range(iterations + 1):
        psd, _ = positive(point, margin)
        if iteration % 50 == 0 or iteration == iterations:
            candidate = affine(psd)
            _, minimum = positive(candidate, 0)
            if minimum > best_minimum:
                best, best_minimum = candidate, minimum
            if minimum >= margin / 2:
                break
        point += 1.65 * (affine(2 * psd - point) - psd)
    return best / metric * scales, {"solver": "Douglas-Rachford", "steps": iteration,
                                   "min_eigenvalue": best_minimum, "scaled_residual": float(residual)}


def projection(system, scales):
    # Every connected component of the incidence matrix can be repaired independently.
    repairs = []
    for component, columns in row_components(system):
        ordered = sorted(columns, key=lambda col: (-scales[col], col))
        rational_rows = [[str(system[i][0].get(col, 0)) for col in ordered] + [str(system[i][1])]
                         for i in component]
        reduced, rank = fmpq_mat(rational_rows).rref()
        for i in range(rank):
            pivot = next(j for j in range(len(ordered) + 1) if reduced[i, j])
            if pivot == len(ordered):
                return None
            terms = [(ordered[j], Q(str(reduced[i, j]))) for j in range(pivot + 1, len(ordered))
                     if reduced[i, j]]
            repairs.append((ordered[pivot], Q(str(reduced[i, len(ordered)])), terms))
    return repairs



def modular_pivots(matrix):
    reduced, rank = matrix.rref()
    pivots, column = [], 0
    for i in range(rank):
        while not reduced[i, column]:
            column += 1
        pivots.append(column)
        column += 1
    return pivots


def sparse_repairs(system, scales):
    # The exact residual is checked again after repair. Modular arithmetic
    # only selects columns and independent equations for the square solves.
    prime = 2_147_483_647

    def residue(value):
        value = Q(value)
        return value.numerator * pow(value.denominator, -1, prime) % prime

    result = []
    for rows, columns in row_components(system):
        rows.sort()
        order = sorted(columns, key=lambda col: (-scales[col], col))
        if not order:
            if any(system[i][1] for i in rows):
                return None
            continue
        index = {col: j for j, col in enumerate(order)}
        modular = nmod_mat(len(rows), len(order), prime)
        for i, r in enumerate(rows):
            for j, value in system[r][0].items():
                modular[i, index[j]] = residue(value)
        pivots = [order[j] for j in modular_pivots(modular)]
        del modular
        if not pivots:
            continue
        chosen = nmod_mat([[residue(system[r][0].get(col, 0)) for r in rows]
                           for col in pivots], prime)
        independent = [rows[j] for j in modular_pivots(chosen)]
        square = fmpq_mat([[str(system[r][0].get(col, 0)) for col in pivots] for r in independent])
        result.append((independent, pivots, square.inv()))
    return result


def recover(sizes, system, scales, candidate):
    repairs = sparse_repairs(system, scales)
    if repairs is None:
        return None
    base = lcm(*(value.denominator for _, value in system))
    for digits in (5, 7, 9, 12, 15, 19, 24):
        denominator = base * 10**digits
        entries = [Q(round(float(value) * denominator), denominator) for value in candidate]
        for rows, pivots, inverse in repairs:
            error = [rhs - sum(coefficient * entries[col] for col, coefficient in row.items())
                     for row, rhs in (system[i] for i in rows)]
            correction = inverse * fmpq_mat([[str(value)] for value in error])
            for i, pivot in enumerate(pivots):
                entries[pivot] += Q(str(correction[i, 0]))
        if any(sum(coefficient * entries[col] for col, coefficient in row.items()) != rhs
               for row, rhs in system):
            return None
        if all(pivot_signs(matrix) is not None for matrix in exact_blocks(entries, sizes)):
            return entries
    return None


def solve(vertices, degree, elevation, mode, iterations):
    problem, why = equations(vertices, degree, elevation, mode)
    if problem is None:
        return None, {"status": why}
    blocks, system, scales = problem
    sizes = [len(basis) for _, _, basis in blocks]
    entries, evidence = optimize(sizes, system, scales, iterations)
    evidence.update({"sizes": sizes, "rows": len(system), "columns": len(scales), "status": "unresolved"})
    if evidence["min_eigenvalue"] <= 0:
        return None, evidence
    exact = recover(sizes, system, scales, entries)
    if exact is None:
        return None, {**evidence, "status": "rational_recovery_failed"}
    data = {"elevation": elevation, "blocks": [
        [center, weight, [[power, paths] for power, paths, _ in basis]]
        for center, weight, basis in blocks], "packed": list(map(str, exact))}
    return data, {**evidence, "status": "exact_feasible"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--path", action="append")
    parser.add_argument("--degree", nargs="+", type=int, choices=DEGREES, default=DEGREES)
    parser.add_argument("--elevation", nargs="+", type=int, default=(0,))
    parser.add_argument("--mode", choices=("grouped", "plain"), default="grouped")
    parser.add_argument("--iterations", type=int, default=100)
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    paths = [tuple(map(int, path)) for path in options.path] if options.path is not None else list(parents(old_paths()))
    for path in paths:
        vertices = triangle(path)
        for degree in options.degree:
            for elevation in options.elevation:
                certificate, evidence = solve(vertices, degree, elevation, options.mode, options.iterations)
                print(json.dumps({"path": path, "degree": degree, "elevation": elevation, **evidence}), flush=True)
                if certificate is not None:
                    if options.output:
                        with options.output.open("a") as handle:
                            handle.write(json.dumps({"path": path, "degree": degree, **certificate},
                                                    separators=(",", ":")) + "\n")
                    break


if __name__ == "__main__":
    main()
