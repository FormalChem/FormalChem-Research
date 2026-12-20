from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from scan_m3 import compositions


def gmultiply(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def gsum(values):
    re = im = 0
    for a, b in values:
        re += a
        im += b
    return re, im


def multiply(left, right):
    return [[gsum(gmultiply(left[i][k], right[k][j]) for k in range(3))
             for j in range(3)] for i in range(3)]


def trace(matrix):
    return gsum(matrix[i][i] for i in range(3))


def gram(rows):
    adjoint = [[(rows[j][i][0], -rows[j][i][1]) for j in range(3)] for i in range(3)]
    return multiply(rows, adjoint)


def diagonal(values):
    return [[(values[i] if i == j else 0, 0) for j in range(3)] for i in range(3)]


def word_sum(n, a, b):
    def traces():
        for positions in combinations(range(n + 4), 4):
            word = diagonal([1, 1, 1])
            for i in range(n + 4):
                word = multiply(word, b if i in positions else a)
            yield trace(word)
    return gsum(traces())


def verify_coefficients():
    # Exponents of three diagonals and six directed off-diagonal entries.
    actual = Counter()
    for path in product(range(3), repeat=4):
        if len(set(path)) > 1:
            edges = tuple(sorted(zip(path, path[1:] + path[:1])))
            actual[tuple(sorted(path)), edges] += 1

    expected = Counter()

    def record(indices, coefficient, *edges):
        expected[tuple(sorted(indices)), tuple(sorted(edges))] += coefficient

    for p, q in product(range(3), repeat=2):
        if p == q:
            continue
        record((p, p, p, q), 4, (p, p), (p, p), (p, q), (q, p))
        if p < q:
            record((p, p, q, q), 4, (p, p), (q, q), (p, q), (q, p))
            record((p, p, q, q), 2, (p, q), (q, p), (p, q), (q, p))
    for p in range(3):
        q, r = (i for i in range(3) if i != p)
        record((p, p, q, r), 4, (p, p), (p, q), (q, r), (r, p))
        record((p, p, q, r), 4, (p, p), (p, r), (r, q), (q, p))
        record((p, p, q, r), 4, (p, q), (q, p), (p, r), (r, p))
    if actual != expected:
        raise ArithmeticError("Directed path coefficients differ")
    print(f"Directed path classes={len(actual)}, nonconstant paths={sum(actual.values())}")


def verify_matrix(n, roots, b):
    a = [value**4 for value in roots]
    a_power = diagonal([value**n for value in roots])
    ab = multiply(a_power, b)
    square = multiply(ab, ab)
    tr_ab4 = trace(multiply(square, square))
    total = word_sum(n, diagonal(a), b)
    words = comb(n + 4, 4)
    count = comb(n + 3, 3)

    def scaled_delta(*indices):
        h = 0
        for i, j, k, l in compositions(n, 4):
            p, q, r, s = indices
            h += a[p]**i * a[q]**j * a[r]**k * a[s]**l
        geom = 1
        for index in indices:
            geom *= roots[index]**n
        return h - count * geom

    beta = [b[i][i][0] for i in range(3)]
    c_squared = [[sum(part**2 for part in b[i][j]) for j in range(3)] for i in range(3)]
    re_triangle = gmultiply(gmultiply(b[0][1], b[1][2]), b[2][0])[0]
    expanded = 0
    for p, q in product(range(3), repeat=2):
        if p == q:
            continue
        c = c_squared[p][q]
        expanded += 4 * beta[p]**2 * c * scaled_delta(p, p, p, q)
        if p < q:
            expanded += (4 * beta[p] * beta[q] * c + 2 * c**2) * scaled_delta(p, p, q, q)
    for p in range(3):
        q, r = (i for i in range(3) if i != p)
        triangle_weight = 8 * beta[p] * re_triangle + 4 * c_squared[p][q] * c_squared[p][r]
        expanded += triangle_weight * scaled_delta(p, p, q, r)
    if total[1] or tr_ab4[1] or count * (total[0] - words * tr_ab4[0]) != words * expanded:
        raise ArithmeticError(f"Word sum does not match the path expansion for n={n}")
    if n == 4 and expanded < 0:
        raise ArithmeticError("Negative n=4 gap")
    return re_triangle < 0


def main():
    verify_coefficients()
    rng = Random(844)
    tested = negative_phase = 0
    for n in (1, 3, 4, 5, 7):
        for trial in range(12):
            roots = [rng.randrange(0, 5) for _ in range(3)]
            rank = 1 + trial % 3
            rows = [[(rng.randrange(-2, 3), rng.randrange(-2, 3)) if j < rank else (0, 0)
                     for j in range(3)] for _ in range(3)]
            negative_phase += verify_matrix(n, roots, gram(rows))
            tested += 1
    print(f"Exact Gaussian-integer Gram instances={tested}, negative triangle phase={negative_phase}")


if __name__ == "__main__":
    main()
