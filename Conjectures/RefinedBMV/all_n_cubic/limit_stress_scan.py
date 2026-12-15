"""Fine scaling-limit search with a Decimal recheck of the lowest margin."""
import argparse
import json
from decimal import Decimal, getcontext
from math import exp, expm1, sqrt
from pathlib import Path

from curvature_scan import curvature, limit_jet


def geometric_jet(x):
    tail = exp(-x)
    value = 2 * expm1(-x) / x
    first = (-2 * tail - value) / x
    second = (2 * tail - 2 * first) / x
    third = (-2 * tail - 3 * second) / x
    return value, first, second, third


def diagonal(x, jet):
    _, value, first, second = jet
    center = exp(-2 * x / 3)
    return value - center, first + 2 * center / 3, second - 4 * center / 9


def relative_margin(alpha, beta, jet_b, diagonal_b):
    jet_a = geometric_jet(alpha)
    ga, ga1, _, _ = jet_a
    gb, gb1, gb2, _ = jet_b
    width = alpha - beta
    h = (ga - gb) / width
    da = (ga1 - h) / width
    db = (h - gb1) / width
    second = (da + db - gb2) / width
    z = second + (da + 2 * db) / 2 + h / 4 + exp(-(alpha + beta) / 3) / 36
    fa, dfa, _ = diagonal(alpha, jet_a)
    fb, dfb, ddfb = diagonal_b
    u, v = dfa / (2 * fa), dfb / (2 * fb)
    p = sqrt(fa * fb) * ((u + v + .5) * (v + .5) + ddfb / (2 * fb) - 2 * v * v)
    return (z - p) / z


def infinite_alpha_relative_margin(jet_b, diagonal_b):
    geom, geom_1, geom_2, _ = jet_b
    f, df, ddf = diagonal_b
    root = sqrt(2 * f)
    k = -geom - root
    first = -geom_1 - df / root
    second = -geom_2 - ddf / root + df**2 / root**3
    return (second + first + k / 4) / k


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    worst = (float("inf"), None, None)
    worst_infinite_alpha = (float("inf"), None)
    nonpositive = 0
    gaps = [10**(-1 + k / 24) for k in range(160)]
    for j in range(65, 2501):
        beta = j / 100
        jet_b = geometric_jet(beta)
        diagonal_b = diagonal(beta, jet_b)
        margin = infinite_alpha_relative_margin(jet_b, diagonal_b)
        if margin < worst_infinite_alpha[0]:
            worst_infinite_alpha = (margin, beta)
        for gap in gaps:
            alpha = beta + gap
            margin = relative_margin(alpha, beta, jet_b, diagonal_b)
            nonpositive += margin <= 0
            if margin < worst[0]:
                worst = (margin, alpha, beta)

    getcontext().prec = 150
    _, alpha, beta = worst
    z, p = curvature(limit_jet(Decimal(str(alpha)), Decimal(str(beta))), Decimal(".5"))
    result = {
        "float_grid_points": 2436 * len(gaps),
        "nonpositive_float_margins": nonpositive,
        "lowest_float_margin_alpha_beta": worst,
        "lowest_float_margin_decimal_recheck": str(1 - p / z),
        "lowest_infinite_alpha_margin_beta": worst_infinite_alpha,
    }
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
