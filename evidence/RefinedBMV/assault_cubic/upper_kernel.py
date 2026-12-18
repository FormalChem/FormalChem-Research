import argparse
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kernel_general"))
from kernel_sdp import compositions


def repeated_polynomial(degree):
    coefficients = [0]*(3*degree+1)
    for i in range(degree+1):
        coefficients[3*i] = i+1
    coefficients[2*degree] -= comb(degree+2, 2)
    return coefficients


def bernstein_cover(coefficients, max_depth):
    degree = len(coefficients)-1
    from math import factorial

    factorials = [factorial(i) for i in range(degree+1)]
    initial = [sum(coefficients[i]*(factorials[j]//factorials[j-i])*factorials[degree-i]
                   for i in range(j+1) if coefficients[i]) for j in range(degree+1)]
    queue = [(0, 0, initial)]
    leaves = Counter()
    while queue:
        depth, index, values = queue.pop()
        if min(values) >= 0:
            leaves[depth] += 1
            continue
        if max(values) < 0 or depth == max_depth:
            return {"status": "unresolved", "dyadic_interval": [index, depth],
                    "negative_endpoints": [values[0] < 0, values[-1] < 0]}
        left, right = [], []
        for k in range(degree+1):
            left.append(values[0] << (degree-k))
            right.append(values[-1] << (degree-k))
            values = [a+b for a, b in zip(values, values[1:])]
        queue.extend(((depth+1, 2*index+1, right[::-1]), (depth+1, 2*index, left)))
    return {"status": "nonnegative", "degree": degree, "leaves_by_depth": dict(leaves)}


def zero_center(degree, max_depth):
    from flint import fmpz_poly

    x = fmpz_poly([0, 1])
    lam = 3*degree
    a = fmpz_poly([int(i % 3 == 0) for i in range(lam+1)])
    b = fmpz_poly(repeated_polynomial(degree))
    c, rem = divmod(b, (1-x)**2)
    assert not rem and min(c.coeffs()) >= 0 and c[0] == 1
    bx = 2*x*b.derivative()
    bxx = 2*x*bx.derivative()
    p, rem = divmod(2*b*bxx - bx**2 - 4*lam*b*bx + 4*lam**2*b**2, (1-x)**3)
    assert not rem
    z = fmpz_poly([(2*i-lam)**2 * coefficient for i, coefficient in enumerate(a.coeffs())])
    # For f(v)=x^(-3n/2)(A-sqrt(B)), x=exp(-v/3), the sign of
    # f''(v) is the sign of Z-P/(4 C^(3/2)). Z is coefficientwise nonnegative.
    # A-sqrt(B)=O(x^(2n)) at zero, so f decays at infinity.
    # Convexity expresses f(|v|) as an integral of triangular kernels
    # (u-|v|)_+ against f''(u) du, each with a nonnegative Fourier transform.
    polynomial = 16*z**2*c**3-p**2
    initial_zeros = next((i for i, z in enumerate(polynomial.coeffs()) if z), 0)
    reduced = polynomial.coeffs()[initial_zeros:]
    result = bernstein_cover(list(map(int, reduced)), max_depth)
    result.update(degree_n=degree, factored_x_power=initial_zeros, c_degree=c.degree())
    return result


def derivatives(terms, point):
    # Return the value, x*d/dx, y*d/dy, and x*y*d^2/(dx dy).
    powers = [[value**i for i in range(max(e[k] for e, _ in terms)+1)]
              for k, value in enumerate(point)]
    d = dx = dy = dxy = 0
    for (i, j, k), coefficient in terms:
        value = coefficient*powers[0][i]*powers[1][j]*powers[2][k]
        d += value
        dx += j*value
        dy += k*value
        dxy += j*k*value
    return d, dx, dy, dxy


def mixed_terms(degree, root=3):
    terms = [(tuple(root*i for i in exponents), 1) for exponents in compositions(degree, 3)]
    terms.append(((degree*root//3,)*3, -comb(degree+2, 2)))
    square1 = [((i+j, 0, k), coefficient) for (i, j, k), coefficient in terms]
    square2 = [((0, i+j, k), coefficient) for (i, j, k), coefficient in terms]
    weight1 = [((i, j+k, 0), coefficient) for (i, j, k), coefficient in terms]
    weight2 = [((i, 0, j+k), coefficient) for (i, j, k), coefficient in terms]
    return terms, square1, square2, weight1, weight2


def mixed_test(terms, degree, point, normalization):
    d, dx, dy, dxy = derivatives(terms[0], point)
    a, _, ay, _ = derivatives(terms[1], point)
    b, bx, by, bxy = derivatives(terms[2], point)
    q, qx, qy, qxy = a*b, a*bx, a*by+ay*b, a*bxy+ay*bx
    assert q > 0
    if normalization == "defect":
        w, wx, _, _ = derivatives(terms[3], point)
        v, _, vy, _ = derivatives(terms[4], point)
    else:
        w = v = 1
        wx = vy = 3*degree
    z = 4*w*v*dxy-2*w*vy*dx-2*v*wx*dy+wx*vy*d
    p = w*v*(2*q*qxy-qx*qy)-w*vy*q*qx-v*wx*q*qy+wx*vy*q*q
    square = z*z*q**3-p*p
    if z <= 0 <= p:
        return True
    if z < 0 and p < 0:
        return square >= 0
    return p > 0 and square <= 0


def ordered_probe(degrees):
    ratios = [Fraction(i, 100) for i in (0, 1, 5, 10, 20, 40, 60, 80, 90, 95, 99)]
    ratios += [Fraction(1, 10**i) for i in (3, 5, 8)] + [1-Fraction(1, 10**i) for i in (3, 5, 8)]
    points = [(a*x, x, Fraction(1)) for a, x in product(ratios, ratios) if x]
    return [
        {"degree": n, "points": len(points), "normalization": norm,
         "positive_mixed_derivative_count": len(failures),
         "first_positive_mixed_derivative": list(map(str, failures[0])) if failures else None}
        for n in degrees for terms in [mixed_terms(n)] for norm in ("monomial", "defect")
        for failures in [[point for point in points if not mixed_test(terms, n, point, norm)]]
    ]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("zero-center", "ordered-probe"))
    parser.add_argument("degrees", type=int, nargs="+")
    parser.add_argument("--max-depth", type=int, default=12)
    args = parser.parse_args()
    result = (ordered_probe(args.degrees) if args.mode == "ordered-probe" else
              [zero_center(n, args.max_depth) for n in args.degrees])
    print(json.dumps(result, indent=2))
