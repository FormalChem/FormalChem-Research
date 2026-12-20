from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, isqrt

from kernel_sdp import compositions, grid_values
from polynomial_gram import ldl_pivots


# K_c(s,t) = [phi_c(s)^T G12 phi_c(t) +
#             c psi_c(s)^T C12 psi_c(t)/(s+t)] / ((c+s)(c+t)),
# phi_c(s)_j = c^(6-j) s^j, j = 0,...,6; psi_c(s) = phi_c(s)[4:7].
G12 = [
    [1, 3, 5, 7, 9, 11, Fraction(9, 4)],
    [3, 9, 15, 21, 27, 33, Fraction(27, 4)],
    [5, 15, 25, 35, 45, 55, Fraction(45, 4)],
    [7, 21, 35, Fraction(141, 2), Fraction(329, 3), Fraction(493, 6), Fraction(91, 4)],
    [9, 27, 45, Fraction(329, 3), Fraction(1357, 6), Fraction(203, 2), Fraction(131, 4)],
    [11, 33, 55, Fraction(493, 6), Fraction(203, 2), 136, Fraction(113, 4)],
    [Fraction(9, 4), Fraction(27, 4), Fraction(45, 4), Fraction(91, 4),
     Fraction(131, 4), Fraction(113, 4), 13],
]
C12 = [
    [Fraction(7, 3), -15, Fraction(11, 2)],
    [-15, 104, Fraction(-77, 2)],
    [Fraction(11, 2), Fraction(-77, 2), 15],
]


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def ratio(numerator, denominator):
    return numerator / denominator if denominator else 0


def gram_terms(degree, c, s, t):
    if degree == 1:
        return c * ((c + 2*s) * (c + 2*t) + s*t), 4*s*s*t*t
    if degree == 2:
        def u(y):
            return c**3 + 2*c*c*y + 2*c*y*y + y**3/2

        def v(y):
            return c*y*y + Fraction(5, 12)*y**3

        return u(s)*u(t) + 12*v(s)*v(t) + Fraction(2, 3)*s**3*t**3, 10*c**3*s*s*t*t
    if degree == 3:
        return c * (c + 3*s) * (c + 3*t), 8*s*s*t*t
    if degree == 4:
        def features(y):
            a = c**6 + 2*c**5*y + 2*c**4*y**2
            b = c**3*y**3
            d = c**2*y**4
            e = 2*c*y**5 + y**6
            return a + 3*b + 4*d + 2*e, b + 2*d + e/6, d, e

        gram = dot(features(s), [a*b for a, b in zip((1, 6, 5, Fraction(5, 6)), features(t))])
        return gram, 20*c**3*s**5*t**5
    if degree == 6:
        def u(y):
            return c**3 + 3*c*c*y + 5*c*y*y + 2*y**3

        def v(y):
            return c*y*y + Fraction(3, 10)*y**3

        return (u(s)*u(t) + 20*v(s)*v(t) + Fraction(6, 5)*s**3*t**3,
                c * (20*c*c*s*s*t*t + 4*s**3*t**3))
    if degree == 12:
        def powers(y):
            return [c**(6-i)*y**i for i in range(7)]

        left, right = powers(s), powers(t)
        return (dot(left, [dot(row, right) for row in G12]),
                c * dot(left[-3:], [dot(row, right[-3:]) for row in C12]))
    raise ValueError(degree)


def centered(degree, c, s, t):
    if degree == 2 and c == 0:
        kernel = 3*s*s*t*t
    elif degree == 4 and c == 0:
        kernel = 5*s**5*t**5
    elif degree == 6 and c == 0:
        kernel = 7*s*s*t*t
    elif degree == 12 and c == 0:
        kernel = 13*s**5*t**5
    else:
        gram, cauchy = gram_terms(degree, c, s, t)
        kernel = ratio(gram + ratio(cauchy, s+t), (c+s)*(c+t))
    return (s-c)*(t-c)*kernel


def defect(degree, root, c, s, t):
    return (sum(c**(root*i)*s**(root*j)*t**(root*k) for i, j, k in compositions(degree, 3))
            - comb(degree+2, 2)*(c*s*t)**(degree*root//3))


def verify(degree):
    root = 1 if degree % 3 == 0 else 3
    # Each monomial in the cleared identity has total degree at most nr+3.
    # An ordinary tensor grid with one more node per coordinate determines it.
    bound = degree * root + 3
    for x, y, z in product(map(Fraction, range(1, bound + 2)), repeat=3):
        total = 0
        for c, s, t in ((x, y, z), (y, z, x), (z, x, y)):
            gram, cauchy = gram_terms(degree, c, s, t)
            total += (s-c)*(t-c)*((s+t)*gram + cauchy)
        assert total == (x+y)*(y+z)*(z+x)*defect(degree, root, x, y, z)
    # All removable singularities in the cyclic equation have two zero
    # coordinates. Homogeneity reduces these boundary rays to (1, 0, 0).
    for x, y, z in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
        x, y, z = map(Fraction, (x, y, z))
        assert defect(degree, root, x, y, z) == sum(
            centered(degree, c, s, t) for c, s, t in ((x,y,z), (y,z,x), (z,x,y)))
    result = {"degree": degree, "root": root, "polynomial_degree_bound": bound,
              "tensor_grid_points": (bound + 1)**3, "boundary_rays_checked": 4,
              "exact_max_coefficient_residual": "0"}
    if degree == 12:
        pivots = [ldl_pivots([list(map(Fraction, row)) for row in matrix]) for matrix in (G12, C12)]
        assert all(block is not None for block in pivots)
        result["exact_ldl_pivots"] = [list(map(str, block)) for block in pivots]
    return result


def sqrt_lower(number, scale):
    return Fraction(isqrt(number.numerator * scale**2 // number.denominator), scale)


def extreme_grid(roots, degree, digits=120):
    # The lower block is exactly rank one. Every upper-block error has
    # absolute value < 1/scale, so subtracting size/scale from the diagonal
    # of the rational approximation certifies PSD of the algebraic block.
    values = grid_values(roots, degree, 3)
    scale = 10**digits
    matrices = []
    evidence = []
    for i in range(len(roots)):
        top = range(i+1, len(roots))
        upper = [[Fraction(0) for _ in top] for _ in top]
        for j, k in combinations_with_replacement(top, 2):
            value = values[i, j, k] - sqrt_lower(values[i, i, k]*values[j, j, k], scale)
            upper[j-i-1][k-i-1] = upper[k-i-1][j-i-1] = value
        for j in range(len(upper)):
            upper[j][j] -= Fraction(len(upper), scale)
        pivots = ldl_pivots(upper)
        negative = False
        if pivots is None:
            for j in range(len(upper)):
                upper[j][j] += Fraction(2*len(upper), scale)
            negative = ldl_pivots(upper) is None
        evidence.append({"center_index": i, "upper_size": len(upper),
                         "upper_positive_definite_interval_certificate": pivots is not None,
                         "upper_not_psd_interval_certificate": negative,
                         "minimum_lower_bound_ldl_pivot": (f"{float(min(pivots)):.16e}" if pivots else None)})
        vertices = [j for j in range(len(roots)) if j != i]
        block = []
        for j, k in combinations_with_replacement(vertices, 2):
            if j > i:
                value = values[i, j, k] - sqrt_lower(values[i, i, k]*values[j, j, k], scale)
            elif k < i:
                value = sqrt_lower(values[j, j, i]*values[k, k, i], scale)
            else:
                value = 0
            block.append(value)
        matrices.extend(block)
    return values, matrices, evidence


if __name__ == "__main__":
    import json
    import sys

    if sys.argv[1:] == ["--large-degree-grids"]:
        from kernel_sdp import GRIDS

        output = {}
        for name, grid in GRIDS.items():
            roots = tuple(map(Fraction, grid))
            records = []
            for degree in (10, 11, 12, 13, 16, 24, 32, 64):
                digits = max(120, 10*degree+30)
                _, _, centers = extreme_grid(roots, degree, digits)
                records.append({"degree": degree, "square_root_enclosure_digits": digits,
                                "centers": centers,
                                "all_upper_blocks_certified": all(r["upper_positive_definite_interval_certificate"]
                                                                  for r in centers),
                                "not_psd_center_indices": [r["center_index"] for r in centers
                                                           if r["upper_not_psd_interval_certificate"]]})
            output[name] = records
    else:
        output = [verify(degree) for degree in (1, 2, 3, 4, 6, 12)]
    print(json.dumps(output, indent=2))
