from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, lcm

from polynomial_gram import exact_blocks, ldl_pivots, rational_affine


def as_integers(values):
    denominator = lcm(*(value.denominator for value in map(Fraction, values)))
    integers = [int(value*denominator) for value in values]
    common = gcd(*integers)
    return [value//common for value in integers] if common else integers


def nullspace(matrix, size):
    if not matrix:
        return [[int(i == j) for j in range(size)] for i in range(size)]
    solved, pivots = rational_affine([list(row)+[0] for row in matrix])
    basis = []
    for i in sorted(set(range(size))-set(pivots)):
        direction = [Fraction(j == i) for j in range(size)]
        for row, pivot in zip(solved, pivots):
            direction[pivot] = -row[i]
        basis.append(as_integers(direction))
    return basis


def exposer(rows, sizes, functional):
    if sum(row[-1]*weight for row, weight in zip(rows, functional)):
        return None
    entry_dual = [sum(row[j]*weight for row, weight in zip(rows, functional) if weight)
                  for j in range(len(rows[0])-1)]
    matrices = list(exact_blocks(entry_dual, sizes))
    for matrix in matrices:
        for i in range(len(matrix)):
            for j in range(len(matrix)):
                matrix[i][j] = Fraction(matrix[i][j], 1 if i == j else 2)
    if not any(matrix[i][i] for matrix in matrices for i in range(len(matrix))):
        return None
    if any(ldl_pivots(matrix) is None for matrix in matrices):
        return None
    return matrices


def restrict(rows, sizes, exposure_matrices, prior=None):
    transforms = []
    for size, matrices in zip(sizes, zip(*exposure_matrices)):
        transforms.append(nullspace([row for matrix in matrices for row in matrix if any(row)], size))
    sparse_transforms = [[[(i, value) for i, value in enumerate(direction) if value]
                          for direction in block] for block in transforms]
    new_rows = []
    for row in rows:
        updated = []
        for matrix, transform in zip(exact_blocks(row[:-1], sizes), sparse_transforms):
            for i, j in combinations_with_replacement(range(len(transform)), 2):
                u, v = transform[i], transform[j]
                value = sum(Fraction(matrix[a][b], 1 if a == b else 2)*c*d
                            for a, c in u for b, d in v if matrix[a][b])
                updated.append(value if i == j else 2*value)
        new_rows.append(tuple(updated)+(row[-1],))
    if prior is not None:
        transforms = [[[sum(c*vector[j] for c, vector in zip(direction, previous))
                         for j in range(len(previous[0]))]
                       for direction in transform]
                      for previous, transform in zip(prior, transforms)]
    return new_rows, transforms


def recover_on_common_denominator(rows, point, sizes):
    import numpy as np
    from scipy.linalg import qr

    coefficients = np.array(rows, dtype=float)[:, :-1]
    coefficients /= np.max(abs(coefficients), axis=1)[:, None]
    _, _, permutation = qr(coefficients, mode="economic", pivoting=True)
    width = len(point)
    best = None
    best_denominator = None
    for order in (tuple(range(width)), tuple(map(int, permutation))):
        reduced, pivots = rational_affine([tuple(row[j] for j in order)+(row[-1],) for row in rows])
        corrections = [(order[pivot], row[-1], [(order[j], coefficient)
                                                 for j, coefficient in enumerate(row[:-1])
                                                 if j != pivot and coefficient])
                       for row, pivot in zip(reduced, pivots)]
        for denominator in (4, 8, 16, 32, 64, 128, 256, 1024, 4096, 100_000, 1_000_000):
            exact = [Fraction(round(float(value)*denominator), denominator) for value in point]
            for index, rhs, terms in corrections:
                exact[index] = rhs-sum(coefficient*exact[j] for j, coefficient in terms)
            matrices = list(exact_blocks(exact, sizes))
            if any(np.min(np.linalg.eigvalsh(np.asarray(matrix, dtype=float))) < -1e-10
                   for matrix in matrices if matrix):
                continue
            positive = [ldl_pivots(matrix) for matrix in matrices]
            if all(pivots is not None and all(value > 0 for value in pivots) for pivots in positive):
                assert all(sum(a*b for a, b in zip(row, exact)) == row[-1] for row in rows)
                max_denominator = max(value.denominator for value in exact)
                if best_denominator is None or max_denominator < best_denominator:
                    best = matrices, positive
                    best_denominator = max_denominator
                if denominator >= best_denominator:
                    break
    return best


def identify_exposer(rows, sizes, dual):
    import numpy as np
    from scipy.linalg import qr

    norm = float(max(abs(dual)))
    if not norm:
        return None
    dual = dual/norm
    for cutoff in (3e-3, 3e-4, 3e-5, 3e-6):
        support = [i for i, value in enumerate(dual) if abs(value) > cutoff]
        forms = []
        for index in support:
            matrices = list(exact_blocks(rows[index][:-1], sizes))
            forms.append([[[Fraction(value, 1 if i == j else 2) for j, value in enumerate(row)]
                           for i, row in enumerate(matrix)] for matrix in matrices])
        coefficients = dual[support]
        for precision in (1e-3, 2e-4, 2e-5):
            conditions = {tuple(rows[index][-1] for index in support)+(0,)}
            for block in zip(*forms):
                floats = np.asarray(block, dtype=float)
                matrix = np.einsum("i,ijk->jk", coefficients, floats)
                matrix_norm = max(1e-16, float(np.linalg.norm(matrix, ord=2)))
                if matrix_norm < precision:
                    directions = np.eye(len(matrix), dtype=int)
                else:
                    _, tri, at = qr(matrix, pivoting=True)
                    rank = sum(abs(tri.diagonal()) > precision)
                    p, q = at[:rank], at[rank:]
                    if len(q):
                        free = np.eye(len(matrix))[:, q]
                        free[p] = -np.linalg.lstsq(matrix[:, p], matrix[:, q], rcond=None)[0]
                        directions = [[Fraction(float(x)).limit_denominator(24) for x in direction]
                                      for direction in free.T]
                    else:
                        directions = []
                for direction in directions:
                    if np.linalg.norm(matrix@np.asarray(direction, dtype=float)) > precision*max(1,matrix_norm):
                        continue
                    for i in range(len(matrix)):
                        row = tuple(sum(a*b for a, b in zip(form[i], direction)) for form in block)
                        if any(row):
                            conditions.add(row+(0,))
            reduced, pivots = rational_affine(sorted(conditions))
            for denominator in (12, 48, 240, 960, 10_000, 100_000_000):
                exact = [Fraction(round(float(x)*denominator), denominator) for x in coefficients]
                for row, pivot in zip(reduced, pivots):
                    exact[pivot] = -sum(a*b for j, (a, b) in enumerate(zip(row, exact)) if j != pivot)
                functional = [0]*len(rows)
                for i, value in zip(support, exact):
                    functional[i] = value
                functional = as_integers(functional)
                certificate = exposer(rows, sizes, functional)
                if certificate is not None:
                    return certificate, functional
    return None
