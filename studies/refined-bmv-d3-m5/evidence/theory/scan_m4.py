import json
from fractions import Fraction
from math import comb, isqrt, prod, sqrt

from scan_m3 import compositions, delta, points


def normalized_radicands(values, p, kernel):
    q, r = (i for i in range(3) if i != p)
    x, y, z = (values[i] for i in (p, q, r))
    g_pq, g_pr, g_qr = (x-y)**2, (x-z)**2, (y-z)**2
    paired_q = g_pq + g_qr
    paired_r = g_pr + g_qr
    target = kernel(x, x, y, z)**2
    a = g_qr / paired_q * kernel(x, x, x, z) * kernel(y, y, x, z) / target
    b = g_qr / paired_r * kernel(x, x, x, y) * kernel(z, z, x, y) / target
    c = g_pq * g_pr / (paired_q * paired_r) * kernel(x, x, y, y) * kernel(x, x, z, z) / target
    return a, b, c


def scan():
    samples = [(x, y) for x, y in points() if x < y < 1]
    minima = [(float("inf"), 0, 0)] * 3
    values = [(float("inf"), 0, 0)] * 3
    for x, y in samples:
        for p in range(3):
            a, b, c = normalized_radicands((x, y, 1.0), p, lambda *v: delta(4, *v))
            lower = sqrt(a + b + c + 2*sqrt(a*b + a*c + b*c)) - 1
            margin = sqrt(a) + sqrt(b) + sqrt(c) - 1
            minima[p] = min(minima[p], (lower, x, y))
            values[p] = min(values[p], (margin, x, y))
    print(json.dumps({"n": 4, "distinct_points": len(samples), "lower_bound_margins": minima,
                      "three_root_margins": values}))


def exact_failed_allocation():
    n = 8

    def kernel(*values):
        h = sum(prod(value**power for value, power in zip(values, exponents))
                for exponents in compositions(n, 4))
        return h / comb(n+3, 3) - prod(values)**(n//4)

    x, y, z = Fraction(0), Fraction(1, 2), Fraction(1)
    radicands = normalized_radicands((x, y, z), 0, kernel)
    scale = 10**6
    upper = sum(Fraction(isqrt(scale**2 * v.numerator // v.denominator) + 1, scale)
                for v in radicands)
    if upper >= 1:
        raise ArithmeticError("The rational upper bound does not disprove the fixed allocation")
    print(json.dumps({"n": n, "p": 1, "x": str(x), "y": str(y),
                      "normalized_radicands": list(map(str, radicands)),
                      "upper_bound_three_root_ratio": str(upper)}))


if __name__ == "__main__":
    scan()
    exact_failed_allocation()
