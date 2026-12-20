from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt

from flint import fmpq, fmpq_mat, nmod_mat


def rational(value):
    return fmpq(value.numerator, value.denominator) if isinstance(value, Fraction) else fmpq(value)


def reduce_affine(rows, order=None):
    width = len(rows[0]) - 1
    if order is None:
        order = range(width)
    if len(rows) * width > 4_000_000:
        return reduce_wide_affine(rows, order)
    return reduce_affine_direct(rows, order)


def reduce_affine_direct(rows, order):
    matrix = fmpq_mat([[rational(row[j]) for j in order] + [rational(row[-1])] for row in rows])
    reduced, rank = matrix.rref()
    equations = {}
    for row in reduced.tolist()[:rank]:
        terms = {order[j]: value for j, value in enumerate(row[:-1]) if value}
        if not terms:
            return None
        pivot = next(iter(terms))
        del terms[pivot]
        equations[pivot] = (row[-1], terms)
    return equations


def modular_pivots(rows, prime):
    def mod(value):
        if isinstance(value, int):
            return value % prime
        a, b = int(value.numerator), int(value.denominator)
        return (a * pow(b, -1, prime)) % prime

    matrix = nmod_mat([[mod(v) for v in row] for row in rows], prime)
    reduced, rank = matrix.rref()
    columns = []
    j = 0
    for i in range(rank):
        while not int(reduced[i, j]):
            j += 1
        columns.append(j)
        j += 1
    return columns


def reduce_wide_affine(rows, order):
    # Select a square pivot submatrix modulo a prime. Recover its inverse
    # and check every omitted row over Q, so the result never depends on
    # the modular rank guess. Processing columns in slabs bounds memory.
    prime = 2_147_483_647
    try:
        columns = [order[i] for i in modular_pivots(([row[j] for j in order] for row in rows), prime)]
        selected = modular_pivots(([row[j] for row in rows] for j in columns), prime) if columns else []
    except ValueError:
        return reduce_affine_direct(rows, order)
    if not selected:
        return reduce_affine_direct(rows, order)
    chosen = [rows[i] for i in selected]
    selected_indices = set(selected)
    dropped = [row for i, row in enumerate(rows) if i not in selected_indices]
    square = fmpq_mat([[rational(row[j]) for j in columns] for row in chosen])
    inverse = square.inv()
    omitted = fmpq_mat([[rational(row[j]) for j in columns] for row in dropped]) if dropped else None
    free = sorted(set(order) - set(columns))
    equations = {pivot: (fmpq(0), {}) for pivot in columns}
    rhs = inverse * fmpq_mat([[rational(row[-1])] for row in chosen])
    if dropped and omitted * rhs != fmpq_mat([[rational(row[-1])] for row in dropped]):
        # Check the coefficient span before declaring the affine system
        # inconsistent. A modular rank loss also produces an RHS mismatch.
        inconsistent = True
    else:
        inconsistent = False
    for i, pivot in enumerate(columns):
        equations[pivot] = (rhs[i, 0], equations[pivot][1])
    for start in range(0, len(free), 96):
        slab = free[start:start + 96]
        reduced = inverse * fmpq_mat([[rational(row[j]) for j in slab] for row in chosen])
        if dropped and omitted * reduced != fmpq_mat([[rational(row[j]) for j in slab] for row in dropped]):
            return reduce_affine_direct(rows, order)
        for pivot, row in zip(columns, reduced.tolist()):
            equations[pivot][1].update((j, v) for j, v in zip(slab, row) if v)
    return None if inconsistent else equations


def pack_indices(sizes):
    offset = 0
    for size in sizes:
        indices = {
            pair: i for i, pair in enumerate(combinations_with_replacement(range(size), 2), offset)
        }
        offset += len(indices)
        yield indices


def affine_form(column, reduced):
    if column not in reduced:
        return {column: fmpq(1)}
    rhs, free = reduced[column]
    terms = {i: -value for i, value in free.items()}
    if rhs:
        terms[-1] = rhs
    return terms


def rational_roots(a, b, c):
    if not c:
        return (-a / b,) if b else ()
    discriminant = b * b - 4 * a * c
    if discriminant < 0:
        return ()
    p, q = int(discriminant.numerator), int(discriminant.denominator)
    numerator, denominator = isqrt(p), isqrt(q)
    if numerator * numerator != p or denominator * denominator != q:
        return ()
    root = fmpq(numerator, denominator)
    return ((-b + root) / (2 * c), (-b - root) / (2 * c)) if root else (-b / (2 * c),)


def kernel_constraints(reduced, fixed, indices, size):
    diagonal = [fixed.get(indices[i, i]) for i in range(size)]
    vectors = [{i: fmpq(1)} for i, a in enumerate(diagonal) if a == 0]
    zero_count = len(vectors)
    if any(a is not None and a < 0 for a in diagonal):
        return None, 0, 0
    for (i, j), col in indices.items():
        if i == j:
            continue
        a, b, c = diagonal[i], fixed.get(col), diagonal[j]
        if a == 0 or c == 0:
            if b is not None and b != 0:
                return None, 0, 0
            continue
        if a is not None and b is not None and c is not None:
            minor = a * c - b * b
            if minor < 0:
                return None, 0, 0
            if minor == 0:
                vectors.append({i: -b / a, j: fmpq(1)})
            continue
        forms = [affine_form(p, reduced) for p in (indices[i, i], col, indices[j, j])]
        for form in forms:
            if form:
                key = next(iter(form))
                break
        else:
            continue
        # Test whether the affine equations force (e_i + r e_j)^T Q
        # (e_i + r e_j) = 0, even when no individual entry is fixed.
        for r in rational_roots(forms[0].get(key, 0), 2 * forms[1].get(key, 0), forms[2].get(key, 0)):
            if r and all(forms[0].get(k, 0) + 2 * r * forms[1].get(k, 0) + r * r * forms[2].get(k, 0) == 0
                         for k in set().union(*forms)):
                vectors.append({i: fmpq(1), j: r})
    return vectors, zero_count, len(vectors) - zero_count


def compress(rows, sizes, extra_kernels=None):
    original_sizes = sizes
    lifts = [
        [{i: fmpq(1)} for i in range(size)] for size in sizes
    ]
    rounds = []
    while sizes:
        reduced = reduce_affine(rows)
        if reduced is None:
            return None, None, lifts, rounds, "affine_inconsistent_after_faces"
        fixed = {i: rhs for i, (rhs, terms) in reduced.items() if not terms}
        packed = list(pack_indices(sizes))
        contracted, next_sizes, new_lifts = [], [], []
        zero_total = rank_one_total = 0
        for block, (indices, size, lift) in enumerate(zip(packed, sizes, lifts)):
            vectors, zeros, rank_ones = kernel_constraints(reduced, fixed, indices, size)
            if vectors is None:
                return None, None, lifts, rounds, "fixed_non_psd_principal_minor"
            zero_total += zeros
            rank_one_total += rank_ones
            if extra_kernels is not None:
                vectors += extra_kernels[block]
            if vectors:
                # Q v = 0 for each exposed v. Eliminate the pivot
                # coordinates of its range and write Q = U H U^T.
                relation = reduce_affine([
                    [vector.get(i, 0) for i in range(size)] + [0] for vector in vectors
                ])
            else:
                relation = {}
            active = [i for i in range(size) if i not in relation]
            col = {i: j for j, i in enumerate(active)}
            transform = [{col[j]: -v for j, v in relation[i][1].items()}
                         if i in relation else {col[i]: fmpq(1)} for i in range(size)]
            new_lift = []
            for row in lift:
                merged = defaultdict(fmpq)
                for i, a in row.items():
                    for j, b in transform[i].items():
                        merged[j] += a * b
                new_lift.append({i: v for i, v in merged.items() if v})
            new_lifts.append(new_lift)
            contracted.append(transform)
            next_sizes.append(len(active))
        extra_kernels = None
        if next_sizes == sizes:
            break
        rounds.append({"sizes_before": sizes, "sizes_after": next_sizes,
                       "fixed_zero_rows": zero_total, "fixed_rank_one_pairs": rank_one_total})
        # Zero-size placeholders retain the indices of the original blocks.
        offsets = list(pack_indices(next_sizes))
        width = sum(map(len, offsets))
        substitutions = []
        for indices, new_indices, transform in zip(packed, offsets, contracted):
            for i, j in indices:
                substitution = defaultdict(fmpq)
                for a, x in transform[i].items():
                    for b, y in transform[j].items():
                        substitution[new_indices[min(a, b), max(a, b)]] += x * y
                substitutions.append(tuple((i, x) for i, x in substitution.items() if x))
        next_rows = []
        for row in rows:
            result = [0] * width + [row[-1]]
            for entry, sub in zip(row[:-1], substitutions):
                if entry:
                    for i, c in sub:
                        result[i] += entry * c
            next_rows.append(result)
        rows, sizes, lifts = next_rows, next_sizes, new_lifts
    assert len(sizes) == len(original_sizes)
    return rows, sizes, lifts, rounds, None


def exact_ldl(matrix):
    size = len(matrix)
    lower = [[fmpq(int(i == j)) for j in range(i + 1)] for i in range(size)]
    diagonal = []
    for i in range(size):
        residuals = [matrix[j][i] - sum(lower[i][k] * lower[j][k] * diagonal[k] for k in range(i))
                     for j in range(i, size)]
        pivot = residuals[0]
        if pivot < 0 or (pivot == 0 and any(residuals[1:])):
            return None
        diagonal.append(pivot)
        if pivot:
            for j, v in enumerate(residuals[1:], i + 1):
                lower[j][i] = v / pivot
    return lower, diagonal
