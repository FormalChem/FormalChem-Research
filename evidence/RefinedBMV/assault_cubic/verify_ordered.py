import argparse
import json
from collections import Counter
from math import comb

from flint import fmpz_poly


# On c < s <= t use F_c(s,t)=(D(c,s,t)-sqrt(D(c,c,t)*D(s,s,t)))/(s*t)^(m/2).
# At fixed c,s and t->infinity both terms of the numerator divided by t^m
# equal 1/((1-(c/t)^root)*(1-(s/t)^root)) up to O(t^(-2*m/3)).
# For D this follows by extending the geometric double sum from i+j<=n;
# for the radicand factors the extended sums are sum_j (j+1)*r^j=(1-r)^-2.
# Hence F_c(s,t)->0. The left boundary is zero by continuity at c>0
# and by homogeneity and the same tail estimate at c=0.
# For a sorted finite sample x, the rectangle differences
# F(x_i,x_j)-F(x_{i-1},x_j)-F(x_i,x_{j+1})+F(x_{i-1},x_{j+1})
# are nonnegative by F_st<=0 and the zero virtual boundaries. Each is the
# weight of the outer product of the indicator of [i,j]; telescoping gives F.


def compositions(n):
    return ((i, j, n-i-j) for i in range(n+1) for j in range(n-i+1))


def coefficient_record(polynomial, degree, radix):
    counts = Counter()
    for power, coefficient in enumerate(polynomial.coeffs()):
        if coefficient:
            v, u = divmod(power, radix)
            assert u+v <= degree
            counts["negative" if coefficient < 0 else "positive"] += 1
    return {"degree": degree, "positive_coefficients": counts["positive"],
            "negative_coefficients": counts["negative"]}


def tensor_check(m, radix, polynomials):
    degree_bound = 8*m-12
    nodes = range(1, degree_bound+2)
    terms = []
    for polynomial, degree in polynomials:
        entries = []
        for power, coefficient in enumerate(polynomial.coeffs()):
            if coefficient:
                v, u = divmod(power, radix)
                entries.append((degree-u-v, u, v, coefficient))
        terms.append((degree, entries))

    for a in nodes:
        powers = [a**i for i in range(degree_bound+1)]
        sections = []
        for degree, entries in terms:
            coefficients = [[0]*(degree+1-v) for v in range(degree+1)]
            for i, j, k, coefficient in entries:
                coefficients[k][j] = coefficient*powers[i]
            sections.append([fmpz_poly(row) for row in coefficients])
        for u in nodes:
            z, q, p, q0, p0, sq = [
                fmpz_poly([coefficient(u) for coefficient in section]) for section in sections
            ]
            for v in nodes:
                zv, qv, pv, q0v, p0v, sqv = (poly(v) for poly in (z, q, p, q0, p0, sq))
                gap = v*(u+v)
                assert qv == gap**2*q0v
                assert pv == gap**3*p0v
                assert sqv == zv*zv*q0v**3-p0v*p0v
    return {"polynomial_degree_bound": degree_bound, "nodes_per_coordinate": len(nodes),
            "grid_points": len(nodes)**3, "max_abs_residual": "0"}


def certificate(n, root, tensor=False):
    m = n*root
    assert m % 3 == 0
    # Encode a^i u^j v^k by z^(j+radix*k) at each known homogeneous degree.
    # The radix exceeds every total degree, so decoding is injective.
    radix = 8*m+1
    z = fmpz_poly([0, 1])
    u, v = z, z**radix
    s, t = 1+u, 1+u+v
    sp = [s**i for i in range(m+1)]
    tp = [t**i for i in range(m+1)]
    center_term = m//3
    terms = Counter({(root*j, root*k): 1 for _, j, k in compositions(n)})
    terms[center_term, center_term] -= comb(n+2, 2)

    d_op = fmpz_poly()
    for (j, k), coefficient in terms.items():
        d_op -= (2*j-m)*(2*k-m)*coefficient*sp[j]*tp[k]

    first = fmpz_poly()
    e_y_first = fmpz_poly()
    second = fmpz_poly()
    e_x_second = fmpz_poly()
    e_y_second = fmpz_poly()
    e_xy_second = fmpz_poly()
    for (j, k), coefficient in terms.items():
        i = m-j-k
        first_term = coefficient*tp[k]
        second_term = coefficient*sp[i+j]*tp[k]
        first += first_term
        e_y_first += k*first_term
        second += second_term
        e_x_second += (i+j)*second_term
        e_y_second += k*second_term
        e_xy_second += (i+j)*k*second_term

    q = first*second
    qx = first*e_x_second
    qy = first*e_y_second+e_y_first*second
    qxy = first*e_xy_second+e_y_first*e_x_second
    p = qx*qy - 2*q*qxy + m*q*(qx+qy) - m*m*q*q
    gap = v*(u+v)
    q0, q_rem = divmod(q, gap**2)
    p0, p_rem = divmod(p, gap**3)
    assert not q_rem and q == gap**2*q0
    assert not p_rem and p == gap**3*p0
    squared = d_op*d_op*q0**3-p0*p0

    # For F = (D - sqrt(Q))/(s*t)^(m/2) and s<t,
    # 4*s*t*(s*t)^(m/2) F_st = -Z + P0/sqrt(Q0)^3.
    # Z>=0 and Z^2 Q0^3 - P0^2>=0 imply F_st<=0 when Q0>0.
    coefficients = {
        "Z": coefficient_record(d_op, m, radix),
        "Q0": coefficient_record(q0, 2*m-4, radix),
        "P0": coefficient_record(p0, 4*m-6, radix),
        "Z_squared_Q0_cubed_minus_P0_squared": coefficient_record(squared, 8*m-12, radix),
    }
    assert all(record["negative_coefficients"] == 0 for record in coefficients.values())
    # This monomial suffices for Q0>0 at a=0 and remains positive for a>=0.
    assert q0[(2*m-4)*radix] > 0
    record = {"degree": n, "root_substitution": root, "homogeneous_degree": m,
              "integer_polynomial_coefficients": coefficients,
              "Q0_coefficient_of_v_to_full_degree": str(q0[(2*m-4)*radix]),
              "factored_identity_coefficient_residual": "0", "status": "verified"}
    if tensor:
        record["tensor_grid"] = tensor_check(m, radix, [
            (d_op, m), (q, 2*m), (p, 4*m), (q0, 2*m-4), (p0, 4*m-6),
            (squared, 8*m-12),
        ])
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("degrees", type=int, nargs="+")
    parser.add_argument("--cube-root", action="store_true")
    parser.add_argument("--tensor", action="store_true")
    args = parser.parse_args()
    output = [certificate(n, 3 if args.cube_root or n % 3 else 1, args.tensor) for n in args.degrees]
    print(json.dumps(output, indent=2))
