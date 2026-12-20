"""High-precision mixed-derivative probes at finite degrees and in the limit."""
import argparse
import json
from pathlib import Path

from decimal import Decimal, getcontext
from math import comb, factorial


def significant(value, digits):
    return format(value, f".{digits}g")


def divided_difference_jet(function, x, y):
    delta = x - y
    value = (function(x, 0) - function(y, 0)) / delta
    dx = (function(x, 1) - value) / delta
    dy = (value - function(y, 1)) / delta
    dxy = (dx - dy) / delta
    dyy = (2 * dy - function(y, 2)) / delta
    return value, dx, dy, dxy, dyy


def finite_jet(n, a, b):
    count = Decimal((n + 1) * (n + 2) // 2)
    r = Decimal(n) / 3

    def function(x, order):
        numerator = [x - x ** (n + 2), 1 - (n + 2) * x ** (n + 1)]
        for j in range(2, order + 1):
            power = n + 2 - j
            numerator.append(-factorial(j) * comb(n + 2, j) * (x**power if power else 1))
        return sum(comb(order, j) * numerator[j] * factorial(order - j)
                   / (1 - x) ** (order - j + 1) for j in range(order + 1)) / count

    value, dx, dy, dxy, dyy = divided_difference_jet(function, a, b)
    center = (a * b) ** r
    first_a, first_b = a * dx - r * center, b * dy - r * center
    second = a * b * dxy + b * dy + b * b * dyy - 2 * r**2 * center

    def diagonal(x):
        center = x ** (2 * r)
        value = function(x, 1) - center
        first = x * function(x, 2) - 2 * r * center
        second = x * function(x, 2) + x * x * function(x, 3)
        second -= 4 * r**2 * center
        return value, first, second

    return value - center, first_a, first_b, second, diagonal(a), diagonal(b)


def limit_jet(alpha, beta):
    def function(x, order):
        tail = (-x).exp()
        numerator = [2 * (tail - 1)] + [2 * (-1)**j * tail for j in range(1, order + 1)]
        return sum(comb(order, j) * numerator[j] * (-1)**(order - j)
                   * factorial(order - j) / x ** (order - j + 1)
                   for j in range(order + 1))

    value, dx, dy, dxy, dyy = divided_difference_jet(function, alpha, beta)
    center = (-(alpha + beta) / 3).exp()
    first_a, first_b = dx + center / 3, dy + center / 3
    second = dxy + dyy - 2 * center / 9

    def diagonal(x):
        center = (-2 * x / 3).exp()
        return (
            function(x, 1) - center,
            function(x, 2) + 2 * center / 3,
            function(x, 3) - 4 * center / 9,
        )

    return value - center, first_a, first_b, second, diagonal(alpha), diagonal(beta)


def curvature(jet, outer_shift, inner_shift=None):
    if inner_shift is None:
        inner_shift = outer_shift
    value, first_a, first_b, second, (fa, da, _), (fb, db, ddb) = jet
    root = (fa * fb).sqrt()
    u, v = da / (2 * fa), db / (2 * fb)
    z = second + outer_shift * (first_a + first_b) + inner_shift * first_b
    z += outer_shift * inner_shift * value
    p = root * ((u + v + inner_shift) * (v + outer_shift) + ddb / (2 * fb) - 2 * v * v)
    return z, p


def grid(dense):
    if dense:
        beta = ["1e-18", "1e-10", "1e-5", ".01", ".1", ".3", "1", "2", "4",
                "8", "16", "32", "64", "128", "256", "512"]
        gaps = beta + [None]
    else:
        beta = ["1e-10", "1e-4", ".03", ".3", "2", "8", "40", "120"]
        gaps = ["1e-10", ".03", "2", "40", None]
    return beta, gaps


def scan(n, gamma, dense):
    beta_nodes, gap_nodes = grid(dense)
    maximum = None
    failures = []
    unresolved = 0
    count = 0
    for beta_string in beta_nodes:
        beta = Decimal(beta_string)
        for gap_string in gap_nodes:
            if n is None and gap_string is None:
                continue
            alpha = beta + Decimal(gap_string) if gap_string is not None else Decimal("Infinity")
            if n is None:
                z, p = curvature(limit_jet(alpha, beta), gamma, 1 - gamma)
                a, b = None, None
                scale = (gamma * beta).exp()
            else:
                a, b = (-alpha / n).exp(), (-beta / n).exp()
                z, p = curvature(finite_jet(n, a, b), -gamma * n, -(1 - gamma) * n)
                scale = (gamma * beta).exp() / n**2
            count += 1
            tolerance = 100 * Decimal(10) ** (1 - getcontext().prec) * max(abs(z), abs(p))
            if abs(z - p) <= tolerance:
                unresolved += 1
            ratio = p / z if z else None
            record = {
                "alpha": significant(alpha, 35),
                "beta": significant(beta, 35),
                "a": None if a is None else significant(a, 35),
                "b": None if b is None else significant(b, 35),
                "ratio": None if ratio is None else significant(ratio, 50),
                "one_minus_ratio": None if ratio is None else significant(1 - ratio, 20),
                "scaled_log_curvature": significant(scale * (p - z), 30),
            }
            if ratio is not None and (maximum is None or ratio > maximum[0]):
                maximum = ratio, record
            if p - z > tolerance:
                failures.append(record)
    return {
        "degree": "limit" if n is None else n,
        "points": count,
        "maximum_sampled_ratio": None if maximum is None else maximum[1],
        "numerically_unresolved": unresolved,
        "positive_curvature_points": len(failures),
        "first_positive_curvature_points": failures[:3],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sweep", type=int, default=0)
    parser.add_argument("--dps", type=int, default=230)
    parser.add_argument("--gamma", default="0.5")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    getcontext().prec = args.dps
    gamma = Decimal(args.gamma)
    if args.sweep:
        records = [scan(n, gamma, False) for n in range(1, args.sweep + 1)]
    else:
        records = [scan(n, gamma, True) for n in (50, 100, 200, 500, 1000, None)]
    result = {"decimal_precision": args.dps, "gamma": args.gamma, "scans": records}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "degrees": len(records),
        "points": sum(row["points"] for row in records),
        "unresolved": sum(row["numerically_unresolved"] for row in records),
        "positive_curvature_points": sum(row["positive_curvature_points"] for row in records),
        "records": records if not args.sweep else [
            row for row in records if row["positive_curvature_points"]
        ][:3],
    }, indent=2))


if __name__ == "__main__":
    main()
