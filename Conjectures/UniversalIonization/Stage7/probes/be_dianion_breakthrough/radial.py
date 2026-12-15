"""One-dimensional spectral enclosures by exact rational Sturm inertia."""

from fractions import Fraction as F
from functools import lru_cache
from math import asinh, ceil, floor, sinh, sqrt

import numpy as np

SCALE = 10**18
WEIGHTED_TAIL_RADIUS = 8192
ORDINARY_TAIL_RADIUS = 512


@lru_cache(maxsize=None)
def radial_grid(start, subdivisions, tail_radius):
    first = F(1, 8192) if start == 0 else start
    nodes = [start] if start == 0 else []
    left = first
    while left < tail_radius:
        right = min(2 * left, tail_radius)
        step = (right - left) / subdivisions
        nodes.extend(left + i * step for i in range(subdivisions))
        left = right
    nodes.append(F(tail_radius))
    return nodes


def div_up(a, b):
    return -((-a) // b)


def inertia(diagonal, off_diagonal):
    """Outward-rounded LDL pivots, returning an exact negative index."""
    lo, hi = diagonal[0]
    if lo <= 0 <= hi:
        raise ArithmeticError("uncertain first pivot")
    count = int(hi < 0)
    for (dlo, dhi), (off_lo, off_hi) in zip(diagonal[1:], off_diagonal):
        squares = (off_lo**2, off_hi**2)
        num_lo = 0 if off_lo <= 0 <= off_hi else min(squares)
        num_hi = max(squares)
        if hi < 0:
            lo, hi = dlo - div_up(num_lo, lo), dhi - num_hi // hi
        else:
            lo, hi = dlo - div_up(num_hi, lo), dhi - num_lo // hi
        if lo <= 0 <= hi:
            raise ArithmeticError("uncertain pivot")
        count += hi < 0
    return count


def potential_terms(radius, beta, charge, angular, ordinary):
    if ordinary:
        return angular / radius**2, charge / radius, F(0), F(1)
    a = beta + radius**2
    return angular / radius**2, charge * beta / (radius * a), radius**2 / (2 * a**2), 1 / a



def screening_bounds(a, b, screening):
    k, outer, ims, scale, tangent = screening
    lower = k / (b + outer) - (ims if a < outer else 0)
    upper = k / (a + outer) - (ims if b <= outer else 0)
    if scale:
        ua, ub = scale / (a + scale), scale / (b + scale)
        values = ((tangent * ua - ua**2 / 2) / scale,
                  (tangent * ub - ub**2 / 2) / scale)
        lower += min(values)
        upper += tangent**2 / (2 * scale) if ub <= tangent <= ua else max(values)
    return lower, upper

def count(z, beta, ell, threshold, *, lower, start=F(0), subdivisions=96, screening=None):
    """Inertia of a lower comparison form or an upper trial form."""
    ordinary = beta is None
    assert screening is None or (ordinary and start > 0)
    angular = F(ell * (ell + 1), 2)
    assert threshold < 0 and (ordinary or threshold < angular - F(3, 8))
    r = F(ORDINARY_TAIL_RADIUS if ordinary else WEIGHTED_TAIL_RADIUS)
    if ordinary:
        assert -threshold - z / r >= 0
        if screening is not None:
            assert screening[1] <= r and screening[4] >= F(1, 2)
    else:
        assert angular - F(3, 8) - threshold - z * beta / r + threshold * beta / r**2 >= 0

    grid = radial_grid(start, subdivisions, r)
    diagonal = [[0, 0] for _ in grid]
    off_diagonal = []
    left_terms = None if start == 0 else potential_terms(start, beta, z, angular, ordinary)
    for i, (a, b) in enumerate(zip(grid, grid[1:])):
        h = b - a
        right_terms = potential_terms(b, beta, z, angular, ordinary)
        kinetic = 1 / (2 * h)
        if a == 0:
            if lower:
                # |u(r)|² <= r * ||u'||² on the first interval.
                loss = z * h + (0 if ordinary else h**4 / (4 * beta**2))
                edge = kinetic - loss / h
                assert edge > 0
            else:
                attraction = z if ordinary else z * beta / (beta + h**2)
                shift = -threshold if ordinary else -threshold / beta
                edge = kinetic + angular / h - attraction / 2 + shift * h / 3
            left_terms = right_terms
            value = edge * SCALE
            diagonal[1] = [floor(value), ceil(value)]
            continue

        al, nl, wl, sl = left_terms
        ar, nr, wr, sr = right_terms
        if lower:
            weight = F(1, 8) / beta if not ordinary and a**2 <= beta <= b**2 else max(wl, wr)
            potential = ar - nl - weight - threshold * sr
        else:
            potential = al - nr - min(wl, wr) - threshold * sl
        if screening is not None:
            potential += screening_bounds(a, b, screening)[0 if lower else 1]
        if lower:
            if potential > 0 and potential * h**2 >= F(1, 2):
                potential = F(0)
            epsilon = max(F(1, 1000), abs(potential) * h**2)
            loss = abs(potential) * (1 + 1 / epsilon)
            # Bubble Dirichlet Poincare with pi² > 9.
            assert loss * h**2 < F(9, 2)
            potential -= epsilon * abs(potential)
        left_terms = right_terms
        mass = potential * h / 6
        local_diagonal = (kinetic + 2 * mass) * SCALE
        for node in (i, i + 1):
            diagonal[node][0] += floor(local_diagonal)
            diagonal[node][1] += ceil(local_diagonal)
        if i:
            off = (mass - kinetic) * SCALE
            off_diagonal.append((floor(off), ceil(off)))

    if lower:
        # Hardy on the tail supplies this Robin boundary term for the weighted operator.
        if not ordinary:
            robin = SCALE / (4 * r)
            diagonal[-1][0] -= ceil(robin)
            diagonal[-1][1] -= floor(robin)
        return inertia(diagonal[1:], off_diagonal)
    return inertia(diagonal[1:-1], off_diagonal[:-1])


def finite_difference(z, beta, ell, *, start=0.0, n=3300, levels=4, screening=None):
    """Candidate eigenvalues used only to select the rational Sturm thresholds."""
    if beta is None:
        end = 55.0
        first = start
    else:
        end = 13.0
        first = asinh(start / sqrt(beta))
    h = (end - first) / (n + 1)
    x = first + h * np.arange(1, n + 1)
    angular = ell * (ell + 1) / 2
    if beta is None:
        potential = angular / x**2 - z / x
        if screening is not None:
            k, outer, ims, scale, tangent = map(float, screening)
            u = scale / (x + scale)
            potential += k / (x + outer) - ims * (x < outer)
            if scale:
                potential += (tangent * u - u**2 / 2) / scale
    else:
        radius = np.sinh(x)
        sech_sq = 1 / (1 + radius**2)
        potential = angular * (1 + 1 / radius**2) - 0.375 + sech_sq / 8 - z * sqrt(beta) / radius
    diagonal = (potential + 1 / h**2).tolist()
    off_squared = 1 / (4 * h**4)

    def numeric_count(t):
        previous = diagonal[0] - t
        negative = int(previous < 0)
        for d in diagonal[1:]:
            previous = d - t - off_squared / previous
            negative += previous < 0
        return negative

    results = []
    for j in range(levels):
        lo, hi = -(z**2) * (1 if beta is None else beta) - 1, -0.003 if beta is None else -0.38
        if numeric_count(hi) <= j:
            break
        for _ in range(24):
            mid = (lo + hi) / 2
            if numeric_count(mid) <= j:
                lo = mid
            else:
                hi = mid
        results.append((lo + hi) / 2)
    return results


def enclose(z, beta, ell, *, fill=4, start=F(0), subdivisions=96, screening=None):
    floor_threshold = F(-1, 25) if beta is None else F(-19, 50)
    estimates = finite_difference(z, None if beta is None else float(beta), ell,
                                  start=float(start), levels=fill, screening=screening)
    rows = []
    for j, estimate in enumerate(estimates):
        if estimate >= float(floor_threshold) - 0.003:
            break
        lo = F(floor(estimate * 1000), 1000) - F(2, 1000)
        hi = F(ceil(estimate * 1000), 1000) + F(2, 1000)
        step = F(2, 1000)
        for _ in range(12):
            if count(z, beta, ell, lo, lower=True, start=start, subdivisions=subdivisions, screening=screening) <= j:
                break
            lo -= step
            step *= 2
        else:
            raise ArithmeticError(("lower search", z, beta, ell, j))
        if beta is not None and hi >= F(ell * (ell+1), 2) - F(3, 8):
            hi = floor_threshold
        step = F(2, 1000)
        while hi < 0 and (beta is None or hi < F(ell * (ell + 1), 2) - F(3, 8)):
            if count(z, beta, ell, hi, lower=False, start=start, subdivisions=subdivisions, screening=screening) > j:
                break
            hi += step
            step *= 2
        else:
            hi = None
        rows.append({"lower": str(lo), "upper": str(hi) if hi is not None else None,
                     "estimate": estimate})
    if len(rows) < fill:
        tail = floor_threshold
        for _ in range(15):
            if count(z, beta, ell, tail, lower=True, start=start, subdivisions=subdivisions, screening=screening) <= len(rows):
                break
            tail -= F(1, 100)
        else:
            raise ArithmeticError(("count at floor", z, beta, ell, tail, rows))
    else:
        tail = F(rows[-1]["lower"])
    return {"ell": ell, "levels": rows, "remaining_lower": str(tail)}


def occupied(spectra, n, field="lower"):
    candidates = []
    for spectrum in spectra:
        ell = spectrum["ell"]
        multiplicity = 2 * (2 * ell + 1)
        for i, row in enumerate(spectrum["levels"]):
            value = row[field]
            if value is not None:
                candidates.extend([(F(value), ell, i)] * multiplicity)
        if field == "lower":
            candidates.extend([(F(spectrum["remaining_lower"]), ell, "remaining")] * n)
    candidates.sort(key=lambda row: row[0])
    filled = candidates[:n]
    return sum(row[0] for row in filled), filled
