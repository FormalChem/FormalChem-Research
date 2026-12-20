#!/usr/bin/env python3
"""Emit exact weighted radial certificates using the Be Riccati proposal algorithm."""

import argparse
from bisect import bisect_right
from fractions import Fraction
from itertools import pairwise, zip_longest
from math import comb, exp, expm1, log, log1p
from pathlib import Path

DESTINATION = Path(__file__).resolve().parents[1] / "lean/W4Ionization/SecondPeriod"
# Each angular channel lists its successive lower bounds and then its floor.
# The number of nodes is the index within the channel list.
SPECS = {
    "BC": (
        ("B", 5, "1/2", ("-6.36 -1.28 -.43", "-.59 -.43", "-.43")),
        ("C", 6, "7/20", ("-6.41 -1.29 -.43", "-.60 -.43", "-.43")),
    ),
    "NO": (
        ("N", 7, "1/4", ("-6.24 -1.26 -.43", "-.56 -.43", "-.43")),
        ("O", 8, "3/20", ("-4.92 -.98 -.40", "-.40")),
    ),
    "FNe": (
        ("F13", 9, "7/50", ("-5.735 -1.128 -.392", "-.419 -.392", "-.392")),
        ("F", 9, "4/25", ("-6.85 -1.50 -.70", "-.70", "-.70")),
        ("Ne", 10, "3/25", ("-6.35 -1.40 -.60", "-.60", "-.60")),
    ),
}


def add(*polys):
    return [sum(column) for column in zip_longest(*polys, fillvalue=0)]


def scale(poly, factor):
    return [coefficient * factor for coefficient in poly]


def multiply(*polys):
    product = [1]
    for poly in polys:
        result = [0] * (len(product) + len(poly) - 1)
        for i, a in enumerate(product):
            for j, b in enumerate(poly):
                result[i + j] += a * b
        product = result
    return product


def derivative(poly):
    return [i * poly[i] for i in range(1, len(poly))] or [0]


def shift(poly, origin):
    return [sum(poly[j] * comb(j, i) * origin ** (j - i) for j in range(i, len(poly)))
            for i in range(len(poly))]


def segment_power(Z, beta, ell, tau, cuts, left, right, reciprocal=False):
    """Reduced residual in powers of t, with r = lo + (hi - lo)t."""
    lo, z_lo = left
    hi, z_hi = right
    width = hi - lo
    r = [lo, width]
    a = add([beta], multiply(r, r))
    q = multiply(*([lo - cut, width] for cut in cuts))
    q_prime = scale(derivative(q), 1 / width)
    q_second = scale(derivative(q_prime), 1 / width)
    potential = add(scale(a, -2 * Z * beta), scale(multiply(r, a), -2 * tau),
                    scale(multiply(r, r, r), -1))
    if reciprocal and lo >= 1:
        # From radius 1 on, interpolate z in 1/r; V = r*z is affine in r.
        slope = (hi * z_hi - lo * z_lo) / width
        intercept = lo * (z_lo - slope)
        V = [lo * z_lo, width * slope]
        first_order = scale(add(multiply(r, q_prime), multiply(V, q)), 2 * (ell + 1))
        second_order = add(multiply(r, r, q_second), scale(multiply(r, V, q_prime), 2),
                           multiply(add([-intercept], multiply(V, V)), q))
        return add(multiply(r, potential, q, q),
                   scale(multiply(a, a, q, add(first_order, second_order)), -1))
    z = [z_lo, z_hi - z_lo]
    z_prime = (z_hi - z_lo) / width
    first_order = scale(add(q_prime, multiply(z, q)), 2 * (ell + 1))
    second_order = add(q_second, scale(multiply(z, q_prime), 2),
                       multiply(add([z_prime], multiply(z, z)), q))
    return add(multiply(potential, q, q),
               scale(multiply(a, a, q, add(first_order, multiply(r, second_order))), -1))


def bernstein_coeffs(power):
    degree = len(power) - 1
    return [sum(power[j] * Fraction(comb(i, j), comb(degree, j)) for j in range(i + 1))
            for i in range(degree + 1)]


def tail_taylor(Z, beta, ell, tau, alpha, end):
    r = [0, 1]
    a = [beta, 0, 1]
    tail = add(scale(multiply(r, a), -2 * Z * beta), scale(multiply(r, r, a), -2 * tau),
               [0, 0, 0, 0, -1], scale(multiply(a, a), ell * (ell + 1) - alpha * (alpha - 1)))
    return shift(tail, end)


def fixed_knots(Z, ell, cuts, alpha, end):
    angular = ell + 1
    values = {Fraction(0): Fraction(-Z, angular) + sum(1 / c for c in cuts)}
    for c in cuts:
        values[c] = -angular / c - sum(1 / (c - d) for d in cuts if d != c)
    values[end] = (alpha - angular) / end - sum(1 / (end - c) for c in cuts)
    return values


class RadialProposal:
    """Numerical candidate generator in s = log(r), with an RK4 solution for u."""

    def __init__(self, Z, beta, ell, tau):
        self.charge = Z
        self.angular = ell + 1
        self.start = log(1e-7)
        self.step = 0.001
        initial_r = exp(self.start)
        correction = -Z * initial_r / self.angular
        # The regular solution is proportional to r**(ell+1) near zero.
        u, rate = 1 + correction, self.angular + (self.angular + 1) * correction
        self.states = [(u, rate)]

        def acceleration(s, value, velocity):
            r = exp(s)
            a = beta + r * r
            weighted_potential = ell * self.angular - 2 * Z * beta * r / a - 2 * tau * r * r / a - (r * r / a)**2
            return velocity + weighted_potential * value

        step = self.step
        for i in range(int((log(4096) - self.start) / step) + 1):
            s = self.start + i * step
            a = acceleration(s, u, rate)
            midpoint_rate = rate + step * a / 2
            b = acceleration(s + step / 2, u + step * rate / 2, midpoint_rate)
            next_midpoint_rate = rate + step * b / 2
            c = acceleration(s + step / 2, u + step * midpoint_rate / 2, next_midpoint_rate)
            right_rate = rate + step * c
            d = acceleration(s + step, u + step * next_midpoint_rate, right_rate)
            u += step * (rate + 2 * midpoint_rate + 2 * next_midpoint_rate + right_rate) / 6
            rate += step * (a + 2 * b + 2 * c + d) / 6
            self.states.append((u, rate))

        self.zeros = []
        for i, ((left, _), (right, _)) in enumerate(pairwise(self.states)):
            if (left > 0) == (right > 0):
                continue
            lo, hi = self.start + i * step, self.start + (i + 1) * step
            for _ in range(40):
                mid = (lo + hi) / 2
                if (self.at_log(mid)[0] > 0) == (left > 0):
                    lo = mid
                else:
                    hi = mid
            self.zeros.append(exp((lo + hi) / 2))

    def at_log(self, s):
        offset = (s - self.start) / self.step
        index = int(offset)
        t = offset - index
        u, rate = self.states[index]
        next_u, next_rate = self.states[index + 1]
        step = self.step
        # Cubic Hermite interpolation with u and du/ds at both endpoints.
        a = 3 * (next_u - u) - step * (2 * rate + next_rate)
        b = 2 * (u - next_u) + step * (rate + next_rate)
        return u + t * (step * rate + t * (a + t * b)), rate + t * (2 * a + 3 * t * b) / step

    def alpha(self, r):
        u, rate = self.at_log(log(r))
        return rate / u

    def z(self, r):
        return (self.alpha(r) - self.angular) / r - sum(1 / (r - c) for c in self.zeros)


def rounded(value, scale):
    return Fraction(round(value * scale), scale)


def proposal_knots(solution, anchors, end, resolution, density):
    # Uniform spacing in log(1+r/0.14) resolves small radii and the far tail.
    log_radius = log1p(float(end) / 0.14)
    free_radii = {rounded(0.14 * expm1(i * log_radius / density), resolution)
                  for i in range(1, density)}
    knots = dict(anchors)
    exact_radii = sorted(map(float, anchors))
    numeric_radii = [0, *solution.zeros, float(end)]
    numeric_z = [-solution.charge / solution.angular + sum(1 / c for c in solution.zeros)]
    numeric_z.extend(-solution.angular / c - sum(1 / (c - d) for d in solution.zeros if c != d)
                     for c in solution.zeros)
    numeric_z.append(solution.z(float(end)))
    corrections = [float(anchors[r]) - z for r, z in zip(sorted(anchors), numeric_z)]
    for r in free_radii:
        radius = float(r)
        if r in knots or r <= 0 or r >= end:
            continue
        index = bisect_right(exact_radii, radius) - 1
        lo, hi = exact_radii[index:index + 2]
        fraction = (radius - lo) / (hi - lo)
        sample = (1 - fraction) * numeric_radii[index] + fraction * numeric_radii[index + 1]
        if any(abs(sample - c) < 0.0002 for c in solution.zeros):
            continue
        correction = (1 - fraction) * corrections[index] + fraction * corrections[index + 1]
        knots[r] = rounded(solution.z(sample) + correction, resolution)
    return sorted(knots.items())


def coarsen(Z, beta, ell, tau, cuts, candidates, anchors, reciprocal):
    """Choose wide chords and accept every retained segment by exact replay."""
    proposal = [(float(r), float(z)) for r, z in candidates]
    radii = [r for r, _ in candidates]
    bound_indices = [bisect_right(radii, r) - 1 for r in sorted(anchors)]
    tau_float = float(tau)
    cuts_float = list(map(float, cuts))
    ratios = {degree: [[comb(i, j) / comb(degree, j) for j in range(i + 1)]
                       for i in range(degree + 1)] for degree in range(5, 9 + 2*len(cuts))}

    def plausible(i, j):
        power = segment_power(Z, float(beta), ell, tau_float, cuts_float, proposal[i], proposal[j], reciprocal)
        tolerance = 1e-12 * max(1.0, max(map(abs, power)))
        return all(sum(a * b for a, b in zip(power, row)) >= -tolerance for row in ratios[len(power) - 1])

    result = [candidates[0]]
    for start, stop in pairwise(bound_indices):
        i = start
        while i < stop:
            # Probe wide chords first and scan finer offsets where rounding matters.
            offsets = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]
            trials = sorted({min(i + offset, stop) for offset in offsets} | {stop})
            good_index = next((index for index in range(len(trials) - 1, -1, -1)
                               if plausible(i, trials[index])), None)
            if good_index is None:
                high = min(i + 16, stop)
            elif good_index == len(trials) - 1:
                high = stop
            else:
                high = trials[good_index + 1] - 1
            for j in range(high, i, -1):
                if plausible(i, j) and min(bernstein_coeffs(segment_power(
                        Z, beta, ell, tau, cuts, candidates[i], candidates[j], reciprocal))) >= 0:
                    break
            else:
                return None
            result.append(candidates[j])
            i = j
    return result


def compact_knots(Z, beta, ell, tau, cuts, knots, anchors, reciprocal):
    """Shrink free denominators while retaining the two incident certificates."""
    def valid(left, right):
        return min(bernstein_coeffs(segment_power(Z, beta, ell, tau, cuts, left, right, reciprocal))) >= 0

    for index in range(1, len(knots) - 1):
        if knots[index][0] in anchors:
            continue
        left, right = knots[index - 1], knots[index + 1]
        for coordinate in (0, 1):
            original = knots[index][coordinate]
            trials = {original.limit_denominator(bound)
                      for bound in (64, 128, 256, 512, 1024, 2048, 4096)}
            for value in sorted(trials, key=lambda x: (x.denominator, abs(x - original), x)):
                if value.denominator >= original.denominator:
                    break
                candidate = (value, knots[index][1]) if coordinate == 0 else (knots[index][0], value)
                if left[0] < candidate[0] < right[0] and valid(left, candidate) and valid(candidate, right):
                    knots[index] = candidate
                    break

    # A simplified knot can make a chord feasible where it previously failed.
    reduced = []
    for knot in knots:
        while (len(reduced) >= 2 and reduced[-1][0] not in anchors
               and valid(reduced[-2], knot)):
            reduced.pop()
        reduced.append(knot)
    return reduced




def generate_certificate(name, Z, beta, ell, tau, cut_count, reciprocal=False):
    """Search numerical proposals; accept only exact depth-zero certificates."""
    slacks = (.15, .1, .06, .04, .02, .012, .006, .002, .0006, .0002, .00006, .00002)
    if Z >= 9:
        slacks = sorted({*slacks, .18, .025, .015, .010, .009, .008, .007}, reverse=True)
    for slack in slacks:
        if float(tau) + slack >= ell * (ell + 1) / 2 - 3 / 8:
            continue
        solution = RadialProposal(Z, float(beta), ell, float(tau) + slack)
        if len(solution.zeros) != cut_count:
            continue
        last = solution.zeros[-1] if cut_count else 0.
        for radius in (1, 2, 4, 8, 16, 32, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 3072):
            if radius <= last:
                continue
            end = Fraction(radius)
            proposed_alpha = Fraction(solution.alpha(radius))
            for bound in (40, 250):
                alpha = proposed_alpha.limit_denominator(bound)
                if min(tail_taylor(Z, beta, ell, tau, alpha, end)) < 0:
                    continue
                for cut_bound in ((100, 1000, 10000) if cut_count else (1,)):
                    cuts = [Fraction(c).limit_denominator(cut_bound) for c in solution.zeros]
                    anchors = fixed_knots(Z, ell, cuts, alpha, end)
                    for resolution in (100000, 1000000, 10000000):
                        candidates = proposal_knots(solution, anchors, end, resolution, density=2000)
                        knots = coarsen(Z, beta, ell, tau, cuts, candidates, anchors, reciprocal)
                        if knots is None:
                            continue
                        knots = compact_knots(Z, beta, ell, tau, cuts, knots, anchors, reciprocal)
                        return cuts, alpha, knots
    raise ArithmeticError(f"{name}: no depth-zero certificate for {tau}")


def rat(value):
    value = Fraction(value)
    num = str(value.numerator)
    label = num if value.denominator == 1 else f"{num} / {value.denominator}"
    return f"({label})" if value.denominator != 1 or value < 0 else label


def render(name, Z, beta, ell, tau, certificate):
    cuts, alpha, knots, reciprocal = certificate
    lines = [
        f"def {name} : RiccatiCert {Z} {rat(beta)} where",
        f"  ell := {ell}",
        f"  tau := {rat(tau)}",
        "  cuts := [" + ", ".join(map(rat, cuts)) + "]",
        f"  tailAlpha := {rat(alpha)}",
        *([ "  reciprocal := true" ] if reciprocal else []),
        "  knots := [",
        ",\n".join(f"    ({rat(r)}, {rat(z)})" for r, z in knots),
        "  ]",
        "",
        f"theorem {name}_valid : RiccatiCertValid {name} := by",
        f"  exact riccatiCertValid_of_check {name} (by decide +kernel)",
        "",
    ]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", nargs="*", metavar="GROUP", help="BC, NO, FNe")
    args = parser.parse_args()
    for group in args.groups or SPECS:
        sections = [
            "import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.SecondPeriod.GeneralRiccati",
            "",
            "namespace W4Ionization.SecondPeriod.RiccatiData",
            "",
            "open GeneralRiccati",
            "",
            "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 0",
            "",
            "-- Generated by scripts/emit_second_period_certs.py.",
            "",
        ]
        for label, Z, beta_text, channels in SPECS[group]:
            beta = Fraction(beta_text)
            for ell, thresholds in enumerate(channels):
                for count, threshold in enumerate(thresholds.split()):
                    tau = Fraction(threshold)
                    name = f"cert{label}{'SPD'[ell]}{count}"
                    reciprocal = True
                    certificate = (*generate_certificate(name, Z, beta, ell, tau, count, reciprocal), reciprocal)
                    print(f"{name}: {len(certificate[2]) - 1} segments", flush=True)
                    sections.append(render(name, Z, beta, ell, tau, certificate))
        sections.extend(("end W4Ionization.SecondPeriod.RiccatiData", ""))
        (DESTINATION / f"RiccatiData{group}.lean").write_text("\n".join(sections))


if __name__ == "__main__":
    main()
