"""Rebuild Hägele's Bernstein certificate using exact integer arithmetic.

The cases n=3 and n=4 reproduce the published certificate. The case n=5
extends the same three-chart calculation to the word sum S_{8,3}.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, factorial


def add(*terms):
    result = defaultdict(int)
    for scale, poly in terms:
        for exponent, value in poly.items():
            result[exponent] += scale * value
    return {exponent: value for exponent, value in result.items() if value}


def mul(left, right):
    result = defaultdict(int)
    for (i, j), u in left.items():
        for (k, l), v in right.items():
            result[i + k, j + l] += u * v
    return {exponent: value for exponent, value in result.items() if value}


def divide_by_y_minus_root(poly, root_power):
    """Divide by Y-X**root_power using the difference of powers identity."""
    result = defaultdict(int)
    remainder = defaultdict(int)
    for (i, j), value in poly.items():
        for h in range(j):
            result[i + root_power * h, j - h - 1] += value
        remainder[i + root_power * j] += value
    if any(remainder.values()):
        raise ArithmeticError("The edge factor does not divide the polynomial")
    return {exponent: value for exponent, value in result.items() if value}


def shift_to_one(poly):
    shifted = defaultdict(int)
    for (i, j), value in poly.items():
        for k in range(i + 1):
            coefficient = comb(i, k) * value
            for l in range(j + 1):
                shifted[k, l] += coefficient * comb(j, l)
    return {exponent: value for exponent, value in shifted.items() if value}


def corner_charts(poly):
    # Chart II substitutes X=rY and divides by the order of vanishing.
    order_zero = min(i + j for i, j in poly)
    low = {(i, i + j - order_zero): value for (i, j), value in poly.items()}
    # Chart I uses X=1-s and Y=1-s(1-t).
    shifted = shift_to_one(poly)
    order_one = min(i + j for i, j in shifted)
    high = defaultdict(int)
    for (i, j), value in shifted.items():
        for l in range(j + 1):
            high[i + j - order_one, l] += value * (-1)**(i + j + l) * comb(j, l)
    return order_zero, order_one, low, {e: v for e, v in high.items() if v}


def bernstein_min(poly, box):
    # Each box axis is (offset + z)/denominator, z in [0, 1].
    p, q = (max(e[i] for e in poly) for i in range(2))
    (x0, dx), (y0, dy) = box
    transform = []
    for degree, offset, denominator in ((p, x0, dx), (q, y0, dy)):
        transform.append([
            [comb(i, h) * offset**(i - h) * denominator**(degree - i)
             for h in range(i + 1)]
            for i in range(degree + 1)
        ])
    first = [[0] * (q + 1) for _ in range(p + 1)]
    for (i, j), value in poly.items():
        for h, a in enumerate(transform[0][i]):
            first[h][j] += value * a
    coeffs = [[0] * (q + 1) for _ in range(p + 1)]
    for h, j in product(range(p + 1), range(q + 1)):
        value = first[h][j]
        if value:
            for l, b in enumerate(transform[1][j]):
                coeffs[h][l] += value * b
    # Clear each axis's binomial denominators with degree!.
    bernstein = []
    for degree in (p, q):
        bernstein.append([
            [comb(k, i) * factorial(i) * factorial(degree - i) for i in range(k + 1)]
            for k in range(degree + 1)
        ])
    first = [
        [sum(coeffs[h][j] * a for h, a in enumerate(row)) for j in range(q + 1)]
        for row in bernstein[0]
    ]
    minimum, i_min, j_min = min(
        (sum(first[i][j] * b for j, b in enumerate(row)), i, l)
        for i in range(p + 1) for l, row in enumerate(bernstein[1])
    )
    denominator = dx**p * dy**q * factorial(p) * factorial(q)
    return Fraction(minimum, denominator), (i_min, j_min)


def certify(n):
    exponent = 1 if n % 3 == 0 else 3
    count = comb(n + 2, 2)

    def scaled_delta(x, y, z):
        # Monomial exponents for N*Delta(x**exponent,y**exponent,z**exponent).
        out = defaultdict(int)
        for a in range(n + 1):
            for b in range(n - a + 1):
                c = n - a - b
                e = tuple(exponent * (a * x[j] + b * y[j] + c * z[j]) for j in range(2))
                out[e] += 1
        geometric = tuple((exponent * n // 3) * (x[j] + y[j] + z[j]) for j in range(2))
        out[geometric] -= count
        return {e: v for e, v in out.items() if v}

    x, y, one = (1, 0), (0, 1), (0, 0)
    delta_x = scaled_delta(x, x, one)
    delta_y = scaled_delta(y, y, one)
    delta_zero = scaled_delta(x, y, one)
    q = add(
        (1, mul(scaled_delta(y, y, x), scaled_delta(one, one, x))),
        (1, mul(scaled_delta(x, x, y), scaled_delta(one, one, y))),
    )
    delta_product = mul(delta_x, delta_y)
    delta_sum = add((1, delta_x), (1, delta_y))
    d = add((1, mul(delta_zero, delta_zero)), (-1, delta_product))
    t_prime = add((1, mul(delta_zero, delta_sum)), (2, delta_product))
    polynomial = add(
        (1, mul(q, mul(t_prime, t_prime))),
        (-1, mul(mul(d, d), mul(delta_sum, delta_sum))),
    )
    quotient = polynomial
    for root in (1, 1, 0, 0):
        quotient = divide_by_y_minus_root(quotient, root)
    diagonal_edge = {(0, 1): 1, (1, 0): -1}
    top_edge = {(0, 1): 1, (0, 0): -1}
    edge_factors = mul(mul(diagonal_edge, diagonal_edge), mul(top_edge, top_edge))
    if mul(quotient, edge_factors) != polynomial:
        raise ArithmeticError("The quotient does not reconstruct the polynomial")

    order_zero, order_one, low, high = corner_charts(quotient)
    print(
        "n:", n, "degrees:", max(map(sum, polynomial)), max(map(sum, quotient)),
        "quotient terms:", len(quotient), "corner orders:", order_zero, order_one,
        flush=True,
    )
    charts = (
        ("I", high, ((0, 2), (0, 1))),
        ("II", low, ((0, 1), (0, 2))),
        ("III", quotient, ((0, 2), (1, 2))),
    )
    for label, chart, box in charts:
        scaled, index = bernstein_min(chart, box)
        value = scaled / count**6
        print(label, "minimum:", value, "approx:", float(value), "index:", index, flush=True)

        if value <= 0:
            raise ArithmeticError(f"chart {label} has a nonpositive Bernstein coefficient")


if __name__ == "__main__":
    for n in (3, 4, 5):
        certify(n)
    print("CERTIFIED")
