"""Independent integer verification of the all-degree cubic reductions."""
import argparse
import json
from fractions import Fraction
from math import comb
from pathlib import Path


def powers(x, n):
    result = [1]
    for _ in range(n):
        result.append(x * result[-1])
    return result


def diagonal(n, x_power, y_power, center):
    f = dx = dy = dxx = dxy = 0
    for j in range(n + 1):
        k = n - j
        term = (j + 1) * x_power[j] * y_power[k]
        f += term
        dx += j * term
        dy += k * term
        dxx += j * j * term
        dxy += j * k * term
    # Multiply Euler derivatives of orders 1 and 2 by 3 and 9.
    return (
        f - center,
        3 * dx - 2 * n * center,
        3 * dy - n * center,
        9 * dxx - 4 * n * n * center,
        9 * dxy - 2 * n * n * center,
    )


def evaluate_direct(n, c, s, t):
    """Euler units are for cube-root coordinates c, s, t."""
    count = comb(n + 2, 2)
    c_power, s_power, t_power = (powers(x**3, n) for x in (c, s, t))
    a, _, at, _, _ = diagonal(n, c_power, t_power, count * (c * c * t) ** n)
    b, bs, bt, bss, bst = diagonal(n, s_power, t_power, count * (s * s * t) ** n)
    m = 3 * n
    assert bt + bs == m * b and bst + bss == m * bs

    h = z_h = section = weighted_section = 0
    for k in range(n + 1):
        section = c**3 * section + t_power[k]
        weighted_section = c**3 * weighted_section + (6 * k - m) * t_power[k]
        j = n - k
        h += s_power[j] * section
        z_h += (m - 6 * j) * s_power[j] * weighted_section
    z = z_h + n * n * count * (c * s * t) ** n
    assert z_h >= 3 * n * h and z > 0

    q = a * b
    qx = a * bs
    qy = at * b + a * bt
    qxy = at * bs + a * bst
    p = qx * qy - 2 * q * qxy + m * q * (qx + qy) - m * m * q * q
    simplified = a * a * (2 * b * bss - bs * bs - m * b * bs) + a * at * b * bt
    assert p == simplified
    assert q > 0
    return z, q, p, a, b


def geometric_jet(n, x, t, order):
    lead = t ** (n + 1)
    numerator = [x * lead - x ** (n + 2), lead - (n + 2) * x ** (n + 1)]
    numerator.extend(-comb(n + 2, i) * (2 if i == 2 else 6) * x ** (n + 2 - i)
                     for i in range(2, order + 1))
    result = [numerator[0] // (t - x)]
    for i in range(1, order + 1):
        result.append((numerator[i] + i * result[-1]) // (t - x))
    return result


def evaluate(n, c, s, t, root=3, gamma=Fraction(1, 2)):
    n_root = n * root
    c_value, s_value, t_value = (x**root for x in (c, s, t))
    count = comb(n + 2, 2)
    center_at = lambda x, y: count * (x * y * t) ** (n_root // 3)
    assert n_root % 3 == 0
    gc, gc1, gc2 = geometric_jet(n, c_value, t_value, 2)
    gs, gs1, gs2, gs3 = geometric_jet(n, s_value, t_value, 3)
    delta = c_value - s_value
    h = (gc - gs) // delta
    hc = (gc1 - h) // delta
    hs = (h - gs1) // delta
    hcs = (hc - hs) // delta
    hss = (2 * hs - gs2) // delta
    e_s = s_value * hs
    e_c = c_value * hc
    e_s_ecs = c_value * s_value * hcs + e_s + s_value**2 * hss
    z_h = n * n * h - 2 * n * e_c - 4 * n * e_s + 4 * e_s_ecs
    z = root * root * z_h + (n_root // 3)**2 * center_at(c, s)
    assert 3 * z_h >= n * h and z > 0

    ac, bs_center = center_at(c, c), center_at(s, s)
    center_power = 2 * (n_root // 3)
    a, b = gc1 - ac, gs1 - bs_center
    at = n_root * a - root * c_value * gc2 + center_power * ac
    bs = root * s_value * gs2 - center_power * bs_center
    bss = root * root * (s_value * gs2 + s_value**2 * gs3) - center_power**2 * bs_center
    bt, bst = n_root * b - bs, n_root * bs - bss
    q = a * b
    qx, qy, qxy = a * bs, at * b + a * bt, at * bs + a * bst
    p = qx * qy - 2 * q * qxy + n_root * q * (qx + qy) - n_root**2 * q * q
    assert p == a * a * (2 * b * bss - bs * bs - n_root * b * bs) + a * at * b * bt
    assert q > 0
    if gamma != Fraction(1, 2):
        shift = gamma - Fraction(1, 2)
        z -= 4 * shift * n_root * root * e_c + 4 * shift**2 * n_root**2 * h
        z += (4 * (gamma - Fraction(1, 3))**2 - Fraction(1, 9)) * n_root**2 * center_at(c, s)
        p += 2 * shift * n_root * q * (qx + qy) - 4 * shift * (gamma + Fraction(1, 2)) * n_root**2 * q * q
    return z, q, p, a, b


def check_z_coefficients(n, root):
    """Check the lower bound for each gap coefficient directly."""
    for v in range(root * n + 1):
        sections = []
        for l in range(n + 1):
            i = n - l
            if root * l < v:
                sections.append((0, 0))
                continue
            weights = [comb(root * k, v) for k in range(l + 1)]
            mass = sum(weights)
            moment = sum(weight * ((2 * k - l)**2 - i * i)
                         for k, weight in enumerate(weights))
            sections.append((mass, moment))
        for u in range(root * n - v + 1):
            mass = moment = 0
            for l, (l_mass, l_moment) in enumerate(sections):
                if root * l - v < u:
                    continue
                weight = comb(root * l - v, u)
                mass += weight * l_mass
                moment += weight * l_moment
            assert 3 * moment >= n * mass


def harmonic_counterexample():
    c, s, t = 0, 1, 5
    z, q, p, a, b = evaluate(1, c, s, t)
    gap_a, gap_b = t - c, t - s
    a0, a_rem = divmod(a, gap_a**2)
    b0, b_rem = divmod(b, gap_b**2)
    assert a_rem == b_rem == 0
    # (a0+b0)*P - 2*Z*Q*gap_a*gap_b*a0*b0 would be <= 0 for the harmonic bound.
    difference = (a0 + b0) * p - 2 * z * q * gap_a * gap_b * a0 * b0
    assert difference > 0 and p * p < z * z * q**3
    return {"degree": 1, "cube_root_inputs": [c, s, t],
            "Z_Q_P": [z, q, p], "A0_B0": [a0, b0],
            "cleared_harmonic_bound_residual": difference}


def normalization_witnesses():
    result = {}
    witnesses = (
        (50, 19, 20, (Fraction(2, 5), Fraction(9, 20), Fraction(11, 20), Fraction(3, 5))),
        (1000, 358, 359, (Fraction(12, 25), Fraction(13, 25))),
    )
    for n, s, t, exponents in witnesses:
        for gamma in exponents:
            z, q, p, _, _ = evaluate(n, 0, s, t, gamma=gamma)
            assert z > 0 and p > 0 and z * z * q**3 < p * p
            result[str(gamma)] = {"degree": n, "cube_root_inputs": [0, s, t],
                                  "exact_sign_of_Z_squared_Q_cubed_minus_P_squared": -1}
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-degree", type=int, default=1000)
    parser.add_argument("--coefficient-degrees", type=int, default=10)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    for n in range(1, args.coefficient_degrees + 1):
        for root in (1, 3):
            check_z_coefficients(n, root)
        for c, s, t in ((0, 1, 2), (1, 3, 4), (5, 6, 8)):
            assert evaluate_direct(n, c, s, t) == evaluate(n, c, s, t)
    count = 0
    for n in range(1, args.max_degree + 1):
        t = 20 * n + 7
        for c, s, t in (
            (0, 1, 2), (0, t - 1, t), (1, 3, 4), (13, 14, 15),
            (t - 6, t - 1, t), (t - 2, t - 1, t),
        ):
            z, q, p, _, _ = evaluate(n, c, s, t)
            assert p >= 0 and z * z * q**3 - p * p > 0, (n, c, s, t)
            count += 1
    record = {
        "consecutive_degrees_pointwise": args.max_degree,
        "exact_non_diagonal_points": count,
        "positive_curvature_points": 0,
        "exact_euler_residual": 0,
        "Z_lower_bound_coefficientwise_check_degrees": args.coefficient_degrees,
        "harmonic_counterexample": harmonic_counterexample(),
        "alternative_normalization_counterexamples": normalization_witnesses(),
    }
    if args.output:
        args.output.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
