"""Coarsen the lithium dianion screened Riccati certificates on their observed knot grid.

Each chord is tried with zero curvature or with the unique quadratic through
one of two central interior grid points. The grid retains the original knots
and any midpoint needed for a depth-zero adjacent chord. A shortest path
minimizes segment count in this candidate family. The emitted Lean code checks
every retained interval independently of this search.
"""

from bisect import bisect_left
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path
import json
import sys

TRACK = Path(__file__).resolve().parents[1]
PROBE = TRACK / "probes/li5_p2_breakthrough"
sys.path[:0] = [str(PROBE), str(TRACK / "probes/he_li_dianion")]

from he4_radial import X, add, derivative, multiply, scale
from li5_p2_radial import KN, PROBLEM, THRESHOLDS
from li5_geometry_p2 import bernstein_nonneg


def coarsen(info, ell, tau):
    cuts = tuple(map(Q, info["cuts"]))
    original = [(Q(r), Q(z)) for r, z in info["knots"]]
    beta, charge = PROBLEM.beta, PROBLEM.Z
    weight = [beta, 0, 1]
    cut_poly = multiply(*[[-cut, 1] for cut in cuts])
    cut_prime = derivative(cut_poly)
    cut_second = derivative(cut_prime)

    def valid(left, right, bend):
        lo, zlo = left
        hi, zhi = right
        slope = (zhi - zlo) / (hi - lo)
        z = [zlo - slope*lo + bend*lo*hi, slope - bend*(lo + hi), bend]
        screen_slope = (PROBLEM.screen(hi) - PROBLEM.screen(lo)) / (hi - lo)
        screen = [PROBLEM.screen(lo) - screen_slope*lo - tau, screen_slope]
        potential = add(scale(weight, -2*charge*beta), scale(multiply(X, weight, screen), 2),
                        [0, 0, 0, -1])
        first = scale(add(cut_prime, multiply(z, cut_poly)), 2*(ell + 1))
        second = add(cut_second, scale(multiply(z, cut_prime), 2),
                     multiply(add(derivative(z), multiply(z, z)), cut_poly))
        residual = add(multiply(potential, cut_poly, cut_poly),
                       scale(multiply(weight, weight, cut_poly, add(first, multiply(X, second))), -1))
        while len(residual) > 1 and residual[-1] == 0:
            residual.pop()
        return bernstein_nonneg(residual, lo, hi, max_depth=0)

    def subdivide(left, right, depth):
        if valid(left, right, Q(0)):
            return [right]
        if depth == 0:
            raise ValueError(("original interval failed", left, right))
        mid = tuple((a + b)/2 for a, b in zip(left, right))
        return subdivide(left, mid, depth - 1) + subdivide(mid, right, depth - 1)

    nodes = [original[0]]
    for left, right in pairwise(original):
        nodes.extend(subdivide(left, right, 8))
    radii = [r for r, _ in nodes]
    anchors = set(KN) | set(cuts) | {radii[-1]}

    def derivative_cap(r, z):
        # Necessary endpoint condition for the exact Riccati residual.
        if r == 0 or r in cuts:
            return None
        a = beta + r*r
        y = (ell + 1)/r + sum(1/(r-cut) for cut in cuts) + z
        return (ell*(ell+1)/r**2 + 2*(PROBLEM.screen(r) - tau - charge*beta/r)/a
                - r*r/a**2 - y*y + (ell+1)/r**2 + sum(1/(r-cut)**2 for cut in cuts))

    caps = [derivative_cap(*point) for point in nodes]

    def curvatures(i, j, slope):
        lo, zlo = nodes[i]
        hi = radii[j]
        if j > i + 1:
            k = min(j-1, max(i+1, bisect_left(radii, (lo+hi)/2)))
            middle = {k, max(i+1, k-1)}
            for k in sorted(middle, key=lambda index: (abs(2*radii[index]-lo-hi), index)):
                r, z = nodes[k]
                yield (z-zlo-slope*(r-lo))/((r-lo)*(r-hi))
        yield Q(0)

    def admissible_bend(i, j):
        lo, zlo = nodes[i]
        hi, zhi = nodes[j]
        slope = (zhi-zlo)/(hi-lo)
        for bend in curvatures(i, j, slope):
            if caps[i] is not None and slope + bend*(lo-hi) > caps[i]:
                continue
            if caps[j] is not None and slope + bend*(hi-lo) > caps[j]:
                continue
            if valid(nodes[i], nodes[j], bend):
                return bend
        return None

    cost = [0]
    parent = [None]
    start = 0
    for j in range(1, len(nodes)):
        # Subdivision already certified the adjacent chord.
        best, previous, curvature = cost[j-1] + 1, j-1, Q(0)
        for i in sorted(range(start, j-1), key=cost.__getitem__):
            if cost[i] + 1 >= best:
                break
            bend = admissible_bend(i, j)
            if bend is not None:
                best, previous, curvature = cost[i] + 1, i, bend
                break
        cost.append(best)
        parent.append((previous, curvature))
        if radii[j] in anchors:
            start = j

    knots = [nodes[-1]]
    bends = []
    j = len(nodes) - 1
    while j:
        i, bend = parent[j]
        knots.append(nodes[i])
        if bend:
            bends.append((radii[i], bend))
        j = i
    return list(reversed(knots)), list(reversed(bends))


def rat(q):
    return str(q) if q.denominator == 1 else f"({q.numerator}/{q.denominator})"


def write_if_changed(path, contents):
    if not path.is_file() or path.read_text() != contents:
        path.write_text(contents)


def main():
    data = json.loads((PROBE / "li5_p2_radial.json").read_text())
    dest = TRACK / "lean/W4Ionization/LithiumDianion"
    imports = []
    header = [
        "import W4Ionization.LithiumDianion.Li5RiccatiInt", "",
        "namespace W4Ionization.LithiumDianion", "",
        "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
    ]
    for name, (ell, _, tau, _), info in zip(("S0", "S1", "S2", "P0"), THRESHOLDS, data, strict=True):
        knots, bends = coarsen(info, Q(ell), tau)
        print(f"{name} {len(info['knots'])} original knots, {len(knots)-1} depth-zero segments", flush=True)
        module = f"Li5RiccatiData{name}"
        imports.append(f"import W4Ionization.LithiumDianion.{module}")
        out = header.copy()
        name = f"li5{name}"
        out.extend([f"def {name} : RiccatiCert where", f"  ell := {rat(Q(ell))}",
                    f"  tau := {rat(tau)}", "  cuts := [" + ", ".join(info["cuts"]) + "]",
                    f"  tailAlpha := {info['tail_power']}",
                    "  bends := [" + ", ".join(f"({rat(r)}, {rat(c)})" for r, c in bends) + "]",
                    "  knots := [",
                    ",\n".join(f"    ({rat(r)}, {rat(z)})" for r, z in knots), "  ]", "",
                    f"theorem {name}_valid : RiccatiCertValid {name} :=",
                    "  li5RiccatiValid_of_integer_check _ (by decide +kernel)", ""])
        out.append("end W4Ionization.LithiumDianion\n")
        write_if_changed(dest / f"{module}.lean", "\n".join(out))
    write_if_changed(dest / "Li5RiccatiData.lean", "\n".join(imports) + "\n")


if __name__ == "__main__":
    main()
