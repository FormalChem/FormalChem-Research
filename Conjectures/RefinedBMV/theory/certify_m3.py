from collections import defaultdict
from math import comb
from sys import argv

from certify_m4 import add, mul, _polynomials
from scan_m3 import compositions


def construct(n):
    power = 1 if n % 3 == 0 else 3
    count = comb(n + 2, 2)

    def scaled_delta(*values):
        out = defaultdict(int)
        for exponents in compositions(n, 3):
            key = tuple(power * sum(k * a[j] for k, a in zip(exponents, values))
                        for j in range(2))
            out[key] += 1
        geometric = tuple((power * n // 3) * sum(a[j] for a in values) for j in range(2))
        out[geometric] -= count
        return {key: value for key, value in out.items() if value}

    x, y, one = (1, 0), (0, 1), (0, 0)
    target = scaled_delta(x, y, one)
    a = mul(scaled_delta(y, y, x), scaled_delta(one, one, x))
    b = mul(scaled_delta(x, x, one), scaled_delta(y, y, one))
    remainder = add((1, mul(target, target)), (-1, a), (-1, b))
    polynomial = add((4, mul(a, b)), (-1, mul(remainder, remainder)))
    quotient = polynomial
    divide = _polynomials["divide_by_y_minus_root"]
    for root in (1, 1, 0, 0):
        quotient = divide(quotient, root)
    return polynomial, quotient


def certify(n):
    polynomial, quotient = construct(n)
    _, order, _, chart = _polynomials["corner_charts"](quotient)
    degree = max(map(sum, quotient))
    s_degree = degree - order
    if any(k > s_degree or l > k + order for k, l in chart):
        raise ArithmeticError("Chart term outside the homogeneous degree bounds")
    # Clear all binomial denominators in the two Bernstein transforms.
    # This returns the integer coefficients after substituting (u,u+a,u+a+b)
    # into the degree-deg homogeneous lift of the edge quotient.
    coefficients = []
    for i in range(s_degree + 1):
        t_degree = i + order
        intermediate = [sum(comb(s_degree-k, i-k) * chart.get((k, l), 0)
                            for k in range(i+1)) for l in range(t_degree+1)]
        coefficients.extend(sum(comb(t_degree-l, j-l) * intermediate[l] for l in range(j+1))
                            for j in range(t_degree+1))
    if min(coefficients) < 0:
        raise ArithmeticError("Negative coefficient in homogeneous gap variables")
    positives = [value for value in coefficients if value > 0]
    print(f"n={n}, total degree={max(map(sum, polynomial))}, quotient degree={degree}, "
          f"positive gap coefficients={len(positives)}/{len(coefficients)}, "
          f"smallest positive integer coefficient={min(positives)}", flush=True)


if __name__ == "__main__":
    for exponent in map(int, argv[1:] or [5]):
        certify(exponent)
