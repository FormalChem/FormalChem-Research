from fractions import Fraction
from pathlib import Path
from runpy import run_path

from scan_m3 import compositions


_polynomials = run_path(Path(__file__).resolve().parents[1] / "paper" / "bernstein_m3_certificate.py")
add = _polynomials["add"]
mul = _polynomials["mul"]
bernstein_min = _polynomials["bernstein_min"]


def times(*polynomials):
    result = {(0, 0): 1}
    for polynomial in polynomials:
        result = mul(result, polynomial)
    return result


def divide_by_one_minus(poly, axis):
    result = {}
    for exponent, coefficient in poly.items():
        for power in range(exponent[axis]):
            key = list(exponent)
            key[axis] = power
            key = tuple(key)
            result[key] = result.get(key, 0) - coefficient
    result = {key: value for key, value in result.items() if value}
    factor = {(0, 0): 1, ((1, 0), (0, 1))[axis]: -1}
    if mul(result, factor) != poly:
        raise ArithmeticError("Nonzero polynomial division remainder")
    return result


def scaled_delta(values):
    h = add(*((1, times(*(value for value, power in zip(values, exponents)
                          for _ in range(power)))) for exponents in compositions(4, 4)))
    difference = add((1, h), (-35, times(*values)))
    return divide_by_one_minus(divide_by_one_minus(difference, 0), 0)


def remove_edges(poly):
    at_zero = min(j for i, j in poly)
    poly = {(i, j - at_zero): value for (i, j), value in poly.items()}
    at_one = 0
    while True:
        try:
            poly = divide_by_one_minus(poly, 1)
        except ArithmeticError:
            return poly, (at_zero, at_one)
        at_one += 1


def construct(p):
    # Eigenvalues (s, s+(1-s)t, 1) and squared gaps divided by (1-s)^2.
    a = [{(1, 0): 1}, {(1, 0): 1, (0, 1): 1, (1, 1): -1}, {(0, 0): 1}]
    u = [{}, {(0, 1): 1}, {(0, 0): 1}]
    q, r = (index for index in range(3) if index != p)

    def g(i, j):
        difference = add((1, u[i]), (-1, u[j]))
        return mul(difference, difference)

    def L(i, j):
        return scaled_delta([a[i], a[i], a[i], a[j]])

    def M(i, j):
        return scaled_delta([a[i], a[i], a[j], a[j]])

    d = [scaled_delta([*a, a[i]]) for i in range(3)]
    denominator_q = add((1, g(q, r)), (1, g(p, q)))
    denominator_r = add((1, g(q, r)), (1, g(p, r)))
    A = times(g(q, r), denominator_r, L(p, r), d[q])
    B = times(g(q, r), denominator_q, L(p, q), d[r])
    C = times(g(p, q), g(p, r), M(p, q), M(p, r))
    target_squared = times(denominator_q, denominator_r, d[p], d[p])
    remainder = add((1, target_squared), (-1, A), (-1, B), (-1, C))
    certificate = add((4, mul(A, B)), (4, mul(A, C)), (4, mul(B, C)),
                      (-1, mul(remainder, remainder)))
    return remove_edges(certificate)


def main():
    for p in range(3):
        poly, factors = construct(p)
        degrees = tuple(max(exponent[axis] for exponent in poly) for axis in range(2))
        minimum, where = bernstein_min(poly, ((0, 1), (0, 1)))
        edge_value = sum(Fraction(value, 2**j) for (i, j), value in poly.items() if i == 0)
        if minimum < 0:
            raise ArithmeticError(f"Negative Bernstein coefficient at {where}")
        if edge_value <= 0:
            raise ArithmeticError("Missing strict positivity on the s=0 edge")
        print(f"p={p+1}, edge powers={factors}, bidegree={degrees}, terms={len(poly)}, "
              f"boxes=1, min Bernstein={minimum}, quotient(0,1/2)={edge_value}", flush=True)


if __name__ == "__main__":
    main()
