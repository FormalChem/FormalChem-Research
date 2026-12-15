from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb

import numpy as np

from kernel_sdp import compositions


def multiply(*polynomials):
    answer = Counter({(0,) * len(next(iter(polynomials[0]))): 1})
    for polynomial in polynomials:
        result = Counter()
        for p, q in product(answer, polynomial):
            result[tuple(x + y for x, y in zip(p, q))] += answer[p] * polynomial[q]
        answer = result
    return answer


def add(*polynomials):
    answer = Counter()
    for polynomial in polynomials:
        answer.update(polynomial)
    return answer


def scale(polynomial, scalar):
    return {key: scalar * value for key, value in polynomial.items()}


def permute(polynomial, permutation):
    return {tuple(term[i] for i in permutation): value for term, value in polynomial.items()}


def variables(size):
    return [{tuple(int(i == j) for j in range(size)): 1} for i in range(size)]


def monomial(*powers):
    return {powers: 1}


def gram_columns(left, right, weight, transform):
    result = []
    for i, j in combinations_with_replacement(range(len(left)), 2):
        feature = multiply(left[i], right[j])
        if i != j:
            feature = add(feature, multiply(left[j], right[i]))
        result.append(transform(multiply(weight, feature)))
    return result


def quartic_problem(aware=False, rational=False):
    x, y, z, w = variables(4)
    p = add(x, z)
    q = add(x, scale(z, -1))
    even = [add(multiply(y, y), scale(multiply(p, p), Fraction(-1, 4))),
            multiply(p, add(y, scale(p, Fraction(-1, 2)))), multiply(q, q)]
    odd = [multiply(q, add(y, scale(p, Fraction(-1, 2)))), multiply(q, p)]
    extra = [add(y, scale(p, Fraction(-1, 2)))]
    one = monomial(0, 0, 0, 0)
    blocks = [(even, one), (odd, one), (extra, multiply(x, z))]
    denominator = one
    if rational:
        denominator = multiply(add(x, y), add(y, z), add(z, w), add(w, x))
        p = scale(p, Fraction(1, 2))
        q = scale(q, Fraction(1, 2))
        h = add(y, scale(p, -1))
        blocks = []
        for degree, weight in ((4, one), (3, multiply(x, z))):
            for parity in (0, 1):
                features = [multiply(*([p]*a + [q]*b + [h]*c))
                            for a, b, c in compositions(degree, 3) if b % 2 == parity and b+c]
                blocks.append((features, weight))
    else:
        blocks.append(([q], multiply(x, z)))
    columns = [gram_columns(left, [permute(f, (0, 3, 2, 1)) for f in left], weight,
                            lambda h: add(h, permute(h, (3, 0, 1, 2))))
               for left, weight in blocks]
    target = {powers: 2 for powers in compositions(4, 4)}
    target[(1, 1, 1, 1)] -= 70
    target = multiply(target, denominator)
    sizes = [len(left) for left, _ in blocks]
    if aware:
        a = add(y, scale(x, -1))
        b = add(z, scale(w, -1))
        for first, second in ((multiply(a, add(x, y)), multiply(b, add(z, w))),
                              (multiply(a, a), multiply(b, b))):
            term = multiply(first, second, denominator)
            columns.append([add(term, permute(term, (3, 0, 1, 2)))])
            sizes.append(1)
    return columns, sizes, target


def cubic_problem(degree, root, cauchy_power=1):
    x, y, z = variables(3)
    degree_total = degree * root
    gram_degree = degree_total + 2*cauchy_power - 2
    cauchy_degree = gram_degree + cauchy_power
    left = [monomial(gram_degree // 2 - i, i, 0) for i in range(gram_degree // 2 + 1)]
    cauchy = [monomial(cauchy_degree // 2 - i, i, 0)
              for i in range(1, cauchy_degree // 2 + 1)]
    difference = multiply(add(y, scale(x, -1)), add(z, scale(x, -1)))
    c_power, s_power, t_power = [multiply(*([f] * cauchy_power)) for f in (x, y, z)]

    def cycle(h):
        polynomial = multiply(difference, h)
        return add(polynomial, permute(polynomial, (1, 2, 0)), permute(polynomial, (2, 0, 1)))

    columns = [gram_columns(left, [permute(f, (0, 2, 1)) for f in left],
                            multiply(add(s_power, t_power), monomial(gram_degree % 2, 0, 0)), cycle),
               gram_columns(cauchy, [permute(f, (0, 2, 1)) for f in cauchy],
                            monomial(cauchy_degree % 2, 0, 0), cycle)]
    target = {tuple(root * p for p in powers): 1 for powers in compositions(degree, 3)}
    balance = (degree_total // 3,) * 3
    target[balance] = target.get(balance, 0) - comb(degree + 2, 2)
    target = multiply(target, add(c_power, s_power), add(s_power, t_power), add(t_power, c_power))
    return columns, [len(left), len(cauchy)], target


def equations(columns, target):
    entries = [entry for block in columns for entry in block]
    keys = sorted(set(target).union(*(entry.keys() for entry in entries)))
    rows = [tuple(entry.get(key, 0) for entry in entries) + (target.get(key, 0),) for key in keys]
    return sorted(set(rows) - {(0,) * (len(entries) + 1)})


def rational_affine(rows):
    work = [list(map(Fraction, row)) for row in rows]
    pivots = []
    lead = 0
    for j in range(len(work[0]) - 1):
        pivot = next((i for i in range(lead, len(work)) if work[i][j]), None)
        if pivot is None:
            continue
        work[lead], work[pivot] = work[pivot], work[lead]
        work[lead] = [x / work[lead][j] for x in work[lead]]
        for i, row in enumerate(work):
            if i != lead and row[j]:
                work[i] = [x - row[j] * y for x, y in zip(row, work[lead])]
        pivots.append(j)
        lead += 1
    if any(row[-1] for row in work[lead:]):
        raise ArithmeticError("The polynomial coefficient equations are inconsistent")
    return work[:lead], pivots


def exposed_faces(rows, sizes):
    entry_maps = []
    offset = 0
    for size in sizes:
        mapping = {}
        for i, j in combinations_with_replacement(range(size), 2):
            mapping[i, j] = mapping[j, i] = offset
            offset += 1
        entry_maps.append(mapping)

    work = list(rows)
    while True:
        reduced, pivots = rational_affine(work)
        fixed = {pivot: row[-1] for row, pivot in zip(reduced, pivots)
                 if sum(bool(x) for x in row[:-1]) == 1}
        new = []
        for mapping, size in zip(entry_maps, sizes):
            null_vectors = [{i: 1} for i in range(size) if fixed.get(mapping[i, i]) == 0]
            for i, j in combinations_with_replacement(range(size), 2):
                if i == j:
                    continue
                x, y, z = (fixed.get(mapping[key]) for key in ((i, i), (i, j), (j, j)))
                if x and y is not None and z is not None and x*z == y*y:
                    null_vectors.append({i: y, j: -x})
            for vector in null_vectors:
                for i in range(size):
                    equation = [0] * (offset + 1)
                    for j, value in vector.items():
                        equation[mapping[i, j]] = value
                    check = equation.copy()
                    for row, pivot in zip(reduced, pivots):
                        if check[pivot]:
                            check = [x - check[pivot] * y for x, y in zip(check, row)]
                    if any(check):
                        new.append(tuple(equation))
        if not new:
            return work
        work.extend(sorted(set(new)))


def ldl_pivots(matrix):
    matrix = [row.copy() for row in matrix]
    pivots = []
    for i in range(len(matrix)):
        pivot = matrix[i][i]
        pivots.append(pivot)
        if pivot < 0 or (pivot == 0 and any(matrix[i][i + 1:])):
            return None
        if pivot:
            for j in range(i + 1, len(matrix)):
                for k in range(j, len(matrix)):
                    matrix[j][k] -= matrix[i][j] * matrix[i][k] / pivot
    return pivots


def exact_blocks(vector, sizes):
    offset = 0
    for size in sizes:
        matrix = [[0] * size for _ in range(size)]
        for i, j in combinations_with_replacement(range(size), 2):
            matrix[i][j] = matrix[j][i] = vector[offset]
            offset += 1
        yield matrix


def solve(rows, sizes, max_iterations=6000):
    equations_float = np.array(rows, dtype=float)
    matrix, target = equations_float[:, :-1], equations_float[:, -1]
    blocks = []
    metric = []
    for size in sizes:
        upper = np.triu_indices(size)
        blocks.append((upper, slice(len(metric), len(metric) + len(upper[0]))))
        metric.extend(np.where(upper[0] == upper[1], 1, 2))
    root = np.sqrt(metric)
    inverse = np.linalg.pinv(matrix / root, rcond=1e-12) / root[:, None]

    def affine(vector):
        return vector + inverse @ (target - matrix @ vector)

    def project(vector):
        result = vector.copy()
        min_eig = float("inf")
        for upper, sl in blocks:
            block = np.zeros((int(upper[0][-1]) + 1,) * 2)
            block[upper] = block[upper[1], upper[0]] = vector[sl]
            vals, vecs = np.linalg.eigh(block)
            min_eig = min(min_eig, vals[0])
            if vals[0] < 0:
                result[sl] = ((vecs * np.maximum(vals, 0)) @ vecs.T)[upper]
        return result, min_eig

    iterate = affine(np.zeros(len(metric)))
    for iteration in range(max_iterations):
        positive, _ = project(iterate)
        corrected = affine(2 * positive - iterate)
        delta = corrected - positive
        if max(abs(delta)) < 1e-12:
            break
        iterate += 1.7 * delta
    candidate = affine(positive)
    return candidate, iteration, max(abs(matrix @ candidate - target)), project(candidate)[1]


def recover(rows, candidate, sizes):
    reduced, pivots = rational_affine(rows)
    for denominator in (4, 12, 60, 240, 1000, 10000, 1000000):
        exact = [Fraction(float(x)).limit_denominator(denominator) for x in candidate]
        for row, pivot in zip(reduced, pivots):
            exact[pivot] = row[-1] - sum(x * y for j, (x, y) in enumerate(zip(row, exact)) if j != pivot)
        matrices = list(exact_blocks(exact, sizes))
        pivots_lists = [ldl_pivots(matrix) for matrix in matrices]
        if all(p is not None for p in pivots_lists):
            assert all(sum(x * y for x, y in zip(row, exact)) == row[-1] for row in rows)
            return matrices, pivots_lists
    return None


if __name__ == "__main__":
    from sys import argv
    if argv[1].startswith("4,4"):
        columns, sizes, target = quartic_problem("schur" in argv[1], "rational" in argv[1])
    else:
        columns, sizes, target = cubic_problem(*map(int, argv[1].split(",")))
    rows = equations(columns, target)
    if "--faces" in argv:
        rows = exposed_faces(rows, sizes)
    candidate, iterations, residual, minimum = solve(rows, sizes)
    print(f"{argv[1]} {sizes=} {len(rows)=} {iterations=} {residual=} {minimum=}")
    if residual < 1e-8 and minimum > -1e-7:
        exact = recover(rows, candidate, sizes)
        print(exact)
