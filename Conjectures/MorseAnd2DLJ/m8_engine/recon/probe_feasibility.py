#!/usr/bin/env python3
"""WP-0 feasibility measurements from the saved landscape survey."""

from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
import json
import os
from pathlib import Path
from random import Random
import resource
import sys
from time import monotonic

THREAD_LIMITS = ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS")
if __name__ == "__main__" and any(os.environ.get(key) != "1" for key in THREAD_LIMITS):
    raise SystemExit("Set OMP_NUM_THREADS, OPENBLAS_NUM_THREADS, MKL_NUM_THREADS and RAYON_NUM_THREADS to 1")

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core import (
    Interval, Jet, LJSpec, MorseSpec, NoClarabel, assert_no_clarabel,
    centered_moment_coeff, distance_moment_coeff, taylor_quadratic_bounds, tensor_denom,
)

TAUS = tuple(map(F, ("0.10", "0.20", "0.25", "0.30", "0.35", "0.40")))
SYMMETRY_TOL = 2e-7
GRAPH_GATE = 10_000


def decimal(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def polynomial(coefficients, x):
    value = 0
    for c in reversed(coefficients):
        value = value * x + c
    return value


def probe_a():
    rng = Random(160)
    violations = Counter()
    exp_results = []
    arithmetic = 0
    sampled = 0
    row_checks = 0
    convexity_checks = 0
    exact_quadratics = 0
    potential_interval_checks = 0

    with localcontext() as ctx:
        ctx.prec = 105
        limit = F(1, 1 << 155)
        tiny = F(1, 1 << 160)
        exp_cases = [
            (F(-16), F(-16)), (F(-3, 4), F(-1, 8)), (F(0), F(0)),
            (F(2), F(2)), (F(16), F(16)), (F(1, 16), F(1, 2)),
            (-tiny, tiny), (F(-1, 4), F(5, 8)),
        ]
        for a, b in exp_cases:
            lo, hi = Interval.rational(a, b).exp().bounds()
            ref_lo, ref_hi = F(decimal(a).exp()), F(decimal(b).exp())
            excess = max(ref_lo - lo, hi - ref_hi)
            sound = lo <= ref_lo <= ref_hi <= hi
            width = hi - lo
            narrow = a == b or b - a <= 2 * tiny
            precise = excess < limit and (not narrow or width < limit)
            violations["exp"] += int(not sound or not precise)
            exp_results.append({"input": [str(a), str(b)], "width": float(width),
                                "endpoint_excess": float(excess), "sound": sound, "precise": precise})
        for _ in range(128):
            a, b, c, d = (F(rng.randrange(1, 1000), rng.randrange(1, 200)) for _ in range(4))
            a, b = sorted((a, b))
            c, d = sorted((c, d))
            x, y = Interval.rational(a, b), Interval.rational(c, d)
            jet = Jet(x, {0: Interval.rational(1)})
            for interval, f_lo, f_hi in (
                (x + y, a + c, b + d), (x - y, a - d, b - c),
                (x * y, a * c, b * d), ((-x).reciprocal(), -1 / a, -1 / b),
                (jet.square().value, a * a, b * b),
                (jet.square().derivatives[0], 2 * a, 2 * b),
            ):
                lo, hi = interval.bounds()
                violations["arithmetic"] += int(not lo <= f_lo <= f_hi <= hi)
                arithmetic += 1
            lo, hi = x.sqrt().bounds()
            violations["arithmetic"] += int(lo * lo > a or hi * hi < b)
            arithmetic += 1

        for i in range(528):
            q_lo = F(rng.randrange(2048, 27648), 8192)
            q_hi = q_lo + (F(0) if i % 31 == 0 else F(rng.randrange(1, 16384), 8192))
            t = q_lo + (q_hi - q_lo) * (F(0), F(1, 2), F(1))[i % 3]
            curvature = (-3, 0, 5)[i % 3]
            bounds = taylor_quadratic_bounds(
                lambda q: (curvature * q.square()).half() + 3 * q - 2,
                lambda q: curvature * q + 3,
                lambda q: Interval.rational(curvature), q_lo, q_hi, t,
            )
            expected = (F(-2), F(3), F(curvature, 2))
            violations["taylor_factor"] += int(bounds.lower != expected or bounds.upper != expected)
            violations["taylor_factor"] += int((bounds.lower_linear is None) != (curvature >= 0))
            violations["taylor_factor"] += int((bounds.upper_linear is None) != (curvature <= 0))
            exact_quadratics += 1
            morse = MorseSpec(F((3, 6, 8)[i % 3]))
            specs = [(morse, morse.envelopes(q_lo, q_hi))]
            if i < 24:
                lj = LJSpec()
                specs.append((lj, lj.envelopes(q_lo, q_hi)))
            points = [q_lo, q_hi, t] + [q_lo + (q_hi - q_lo) * F(j, 21) for j in range(1, 21)]
            for spec, envelopes in specs:
                range_lo, range_hi = spec.energy_range(q_lo, q_hi)
                for q in points:
                    x = decimal(q)
                    r = x.sqrt()
                    q_interval = Interval.rational(q)
                    if isinstance(spec, MorseSpec):
                        rho = decimal(spec.rho)
                        u = (rho * (1 - r)).exp()
                        s = u * (u - 1)
                        tau, gamma = r * s, s / r
                        a = -2 * rho * gamma
                        parallel = 2 * rho ** 2 * (2 * u ** 2 - u)
                        u_second = rho * (rho * r + 1) * u / (4 * r ** 3)
                        lo, hi = spec.u_second_interval(q_interval).bounds()
                        violations["convexity"] += int(not 0 < lo <= F(u_second) <= hi)
                        convexity_checks += 1
                    else:
                        u = x ** -3
                        tau = 2 * u * (u - 1)
                        gamma = tau / x
                        a = 12 * (1 - u) / x ** 4
                        parallel = 156 / x ** 7 - 84 / x ** 4
                    energy = u * (u - 2)
                    values = {"q": q, "u": F(u), "w": F(u * u), "energy": F(energy),
                              "tau": F(tau), "gamma": F(gamma)}
                    # Allow the last digits of the independent Decimal witnesses
                    # to round either way, including at exact contact points.
                    tolerance = F(1, 10 ** 90)
                    if q in (q_lo, q_hi, t):
                        samples = (tau, gamma, a, parallel, (parallel - a) / x)
                        enclosures = (spec.virial_interval(q_interval), spec.gamma_interval(q_interval),
                                      *spec.radial_hessian_intervals(q_interval))
                        for sample, enclosure in zip(samples, enclosures, strict=True):
                            lo, hi = enclosure.bounds()
                            violations["potential_intervals"] += int(not lo - tolerance <= F(sample) <= hi + tolerance)
                            potential_interval_checks += 1
                    violations["energy_range"] += int(
                        not range_lo - tolerance <= values["energy"] <= range_hi + tolerance)
                    for row in envelopes:
                        bound = polynomial(row.coefficients, values[row.argument])
                        residual = values[row.output] - bound
                        if row.sense == "upper":
                            residual = -residual
                        violations["envelopes"] += int(residual < -tolerance)
                        row_checks += 1
                    for bound, sign in ((bounds.lower_linear, 1), (bounds.upper_linear, -1)):
                        if bound is not None:
                            value = polynomial(expected, q)
                            violations["taylor_secant"] += int(sign * (value - polynomial(bound, q)) < 0)
                    sampled += 1
                # Independent corners of the lifted u box for the w(u) rows.
                if isinstance(spec, MorseSpec):
                    u_lo = spec.u_interval(Interval.rational(q_hi)).bounds()[0]
                    u_hi = spec.u_interval(Interval.rational(q_lo)).bounds()[1]
                else:
                    u_lo, u_hi = q_hi ** -3, q_lo ** -3
                for u in (u_lo, u_hi):
                    for row in envelopes:
                        if row.output == "w":
                            residual = u * u - polynomial(row.coefficients, u)
                            violations["lifted_corners"] += int(residual * (1 if row.sense == "lower" else -1) < 0)
                            row_checks += 1
    return {"exp": exp_results, "arithmetic_checks": arithmetic, "morse_intervals": 528,
            "lj_intervals": 24, "taylor_intervals": exact_quadratics, "points": sampled,
            "envelope_row_checks": row_checks, "convexity_checks": convexity_checks,
            "potential_interval_checks": potential_interval_checks,
            "violations": dict(violations)}


def probe_b():
    rng = np.random.default_rng(20261210)
    dimensions = {}
    for d in (2, 3):
        counts = Counter()
        min_slack = [float("inf"), float("inf")]
        min_eigenvalue = float("inf")
        max_tensor_error = 0.0
        simplex = np.linalg.eigh(np.eye(d + 1) - np.ones((d + 1, d + 1)) / (d + 1))[1][:, 1:]
        samples = [simplex, np.vstack((simplex, -simplex))]
        samples += [rng.normal(size=(k, d)) for k in range(d + 1, 10) for _ in range(40)]
        for sample_index, x in enumerate(samples):
            k = len(x)
            edges = np.array(tuple(combinations(range(k), 2)))
            displacement = x[edges[:, 0]] - x[edges[:, 1]]
            q = np.einsum("ed,ed->e", displacement, displacement)
            W = np.outer(q, q)
            overlap = (edges[:, None, :, None] == edges[None, :, None, :]).sum(axis=(2, 3))
            coef = np.array([float(centered_moment_coeff(d, k, j)) for j in range(3)])
            diag = np.trace(W)
            slacks = (diag - float(distance_moment_coeff(d, k)) * W.sum(),
                      diag - (coef[overlap] * W).sum())
            scale = max(1, diag)
            for i, slack in enumerate(slacks):
                min_slack[i] = min(min_slack[i], slack / scale)
                counts[("distance_moment", "centered_distance_moment")[i]] += int(slack < -1e-12 * scale)
            if sample_index == 0:
                counts["simplex_moment_equalities"] += sum(int(abs(slack) > 1e-12 * scale) for slack in slacks)
            squared_distances = np.zeros((k, k))
            squared_distances[edges[:, 0], edges[:, 1]] = q
            squared_distances += squared_distances.T
            i, j = edges.T
            dot2 = (squared_distances[np.ix_(i, j)] + squared_distances[np.ix_(j, i)]
                    - squared_distances[np.ix_(i, i)] - squared_distances[np.ix_(j, j)])
            denom = tensor_denom(d)
            K = ((denom // 4) * dot2 ** 2 - (denom // d) * W) / denom
            trace_free = (displacement[:, :, None] * displacement[:, None, :]
                          - q[:, None, None] * np.eye(d) / d).reshape(len(edges), d * d)
            eigenvalue = np.linalg.eigvalsh(K)[0] / scale
            tensor_error = np.max(np.abs(K - trace_free @ trace_free.T)) / scale
            min_eigenvalue = min(min_eigenvalue, eigenvalue)
            max_tensor_error = max(max_tensor_error, tensor_error)
            counts["tensor_psd"] += int(eigenvalue < -1e-12)
            counts["tensor_identity"] += int(tensor_error > 1e-12 or denom != {2: 4, 3: 12}[d])
        dimensions[str(d)] = {
            "configurations": len(samples), "regular_simplex_configurations": 1,
            "min_normalized_slacks": min_slack, "min_normalized_tensor_eigenvalue": min_eigenvalue,
            "max_normalized_tensor_error": max_tensor_error, "violations": dict(counts),
        }
    return dimensions


@lru_cache(maxsize=None)
def edges(n):
    return tuple(combinations(range(n), 2))


def partitions(n, maximum=None):
    if n == 0:
        yield ()
        return
    for size in range(min(n, maximum or n), 0, -1):
        for rest in partitions(n - size, size):
            yield (size, *rest)


@lru_cache(maxsize=None)
def burnside(n):
    """Count unlabeled graphs by size by averaging fixed edge sets."""
    pairs = edges(n)
    lookup = {pair: i for i, pair in enumerate(pairs)}
    counts = [0] * (len(pairs) + 1)
    group_order = factorial(n)
    for cycle_type in partitions(n):
        centralizer = 1
        for length, multiplicity in Counter(cycle_type).items():
            centralizer *= length ** multiplicity * factorial(multiplicity)
        action = []
        for length in cycle_type:
            first = len(action)
            action.extend([*range(first + 1, first + length), first])
        images = [lookup[tuple(sorted((action[i], action[j])))] for i, j in pairs]
        unseen = set(range(len(pairs)))
        fixed = [1] + [0] * len(pairs)
        while unseen:
            start = e = unseen.pop()
            size = 1
            while images[e] != start:
                e = images[e]
                unseen.remove(e)
                size += 1
            for k in range(len(pairs), size - 1, -1):
                fixed[k] += fixed[k - size]
        weight = group_order // centralizer
        for i, value in enumerate(fixed):
            counts[i] += weight * value
    assert all(count % group_order == 0 for count in counts)
    return tuple(count // group_order for count in counts)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def canonical(adjacency, degrees):
    """Exact canonical key by equitable refinement and individualization."""
    degree_cells = defaultdict(int)
    for i, degree in enumerate(degrees):
        degree_cells[degree] |= 1 << i
    cells = tuple(mask for _, mask in sorted(degree_cells.items()))

    def key(cells):
        while len(cells) < len(adjacency):
            refined = []
            branch = None
            for mask in cells:
                if mask & (mask - 1) == 0:
                    refined.append(mask)
                    continue
                signatures = defaultdict(int)
                for i in vertices(mask):
                    signature = tuple((adjacency[i] & color).bit_count() for color in cells)
                    signatures[signature] |= 1 << i
                refined.extend(value for _, value in sorted(signatures.items()))
                if branch is None and len(signatures) == 1:
                    branch = len(refined) - 1
            if len(refined) == len(cells):
                mask = cells[branch]
                others = []
                for i in vertices(mask):
                    if any((adjacency[i] ^ adjacency[j]) & ~((1 << i) | (1 << j)) == 0
                           for j in others):
                        continue
                    others.append(i)
                if len(others) == 1:
                    cells = cells[:branch] + tuple(1 << i for i in vertices(mask)) + cells[branch + 1:]
                    continue
                return min(key(cells[:branch] + (1 << i, mask ^ (1 << i)) + cells[branch + 1:])
                           for i in others)
            cells = tuple(refined)

        order = [bit.bit_length() - 1 for bit in cells]
        return sum(1 << e for e, (i, j) in enumerate(edges(len(order)))
                   if adjacency[order[i]] & cells[j])

    return key(cells)


def adjacency_rows(n, mask):
    rows = [0] * n
    for e in vertices(mask):
        i, j = edges(n)[e]
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return tuple(rows)


def enumerate_graphs(n, parents, maximum_degree, maximum_edges, deadline):
    """Induce every class by adding a vertex of minimum degree."""
    graphs = set()
    new_vertex = 1 << (n - 1)
    subsets = sorted(range(new_vertex), key=int.bit_count)
    for index, parent in enumerate(sorted(parents, key=int.bit_count)):
        if index % 16 == 0 and monotonic() >= deadline:
            return graphs, False
        adjacency = adjacency_rows(n - 1, parent)
        degrees = tuple(row.bit_count() for row in adjacency)
        high, low = max(degrees), min(degrees)
        if high > maximum_degree:
            continue
        new_limit = min(low + 1, maximum_degree, maximum_edges - parent.bit_count())
        required = sum(1 << i for i, deg in enumerate(degrees) if deg == low)
        forbidden = sum(1 << i for i, deg in enumerate(degrees) if deg == maximum_degree)
        for subset in subsets:
            degree = subset.bit_count()
            if degree > new_limit:
                break
            if (subset & forbidden) or (degree > low and subset & required != required):
                continue
            rows = tuple(row | (new_vertex if subset >> i & 1 else 0)
                         for i, row in enumerate(adjacency)) + (subset,)
            graph = canonical(rows, tuple(row.bit_count() for row in rows))
            graphs.add(graph)
    return graphs, True


@lru_cache(maxsize=None)
def incident_masks(n, k):
    return tuple(sum(1 << e for e, (i, j) in enumerate(edges(n)) if i in deleted or j in deleted)
                 for deleted in combinations(range(n), k))


def incident_maxima(n, mask):
    return tuple(max((mask & covered).bit_count() for covered in incident_masks(n, k))
                 for k in (1, 2, 3))


def planar(rows):
    """Exact Wagner-minor test for the small strong graphs in this probe."""
    def has_forbidden_minor(rows):
        n = len(rows)
        if n < 5 or sum(row.bit_count() for row in rows) < 18:
            return False
        if any(all(sum((rows[i] >> j) & 1 for j in group if j != i) == 4 for i in group)
               for group in combinations(range(n), 5)):
            return True
        full = (1 << n) - 1
        for group in combinations(range(n), 3):
            common = full
            for i in group:
                common &= rows[i]
            if common.bit_count() >= 3:
                return True
        # Vertex/edge deletion at the terminal subgraph test accounts for
        # unused vertices and extra edges in each contracted graph.
        for i, j in edges(n):
            if (rows[i] >> j) & 1:
                merged = rows[i] | rows[j]
                remapped = tuple(
                    (r & ((1 << j) - 1)) | ((r >> (j + 1)) << j)
                    for a, row in enumerate(rows) if a != j
                    for r in ((merged & ~(1 << i)) if a == i else
                              (row | (1 << i)) if row >> j & 1 else row,)
                )
                if has_forbidden_minor(remapped):
                    return True
        return False

    return not has_forbidden_minor(rows)


def strong_geometry(n, weak, degree_cap):
    strong = ((1 << len(edges(n))) - 1) ^ weak
    if strong.bit_count() > 3 * n - 6:
        return False
    rows = adjacency_rows(n, strong)
    if any(row.bit_count() > degree_cap for row in rows):
        return False
    if any(all(rows[i] >> j & 1 for i, j in combinations(group, 2))
           for group in combinations(range(n), 4)):
        return False
    return planar(rows)


def kissing_degree(n, r_min, r_max):
    for k in range(6, n):
        angle = F(44, 7 * k)  # 2*pi/k is strictly below this.
        cosine_lower = 1 - angle ** 2 / 2 + angle ** 4 / 24 - angle ** 6 / 720
        # Squared separation is convex in either radius. Check the corners
        # of [r_min, r_max]**2 for two neighbors separated by angle <= 2*pi/k.
        if max(a*a + b*b - 2*a*b*cosine_lower
               for a in (r_min, r_max) for b in (r_min, r_max)) < r_min ** 2:
            return k - 1
    return n - 1


def energy_upper(spec, points):
    total = Interval.rational(0)
    for i, j in edges(len(points)):
        q = sum((a - b) ** 2 for a, b in zip(points[i], points[j], strict=True))
        total += spec.energy_interval(Interval.rational(q))
    return total.bounds()[1]


def survey_targets(survey):
    for d, rows in ((2, survey["lj_2d"]), (3, survey["morse_3d"])):
        baselines = {}
        upper_witnesses = {}
        for row in sorted(rows, key=lambda r: r["n"]):
            rho = F(str(row["rho"])) if d == 3 else None
            if d == 3 and rho not in (3, 6):
                continue
            n = row["n"]
            minimum = row["minimum"]
            # A decimal margin absorbs survey rounding, conditional on the
            # reported basin being the global minimum and its energy accuracy.
            baselines[n, rho] = F(minimum["energy_extended_precision"]) - F(1, 10 ** 12)
            if n < d + 2:
                continue
            spec = LJSpec() if rho is None else MorseSpec(rho)
            points = tuple(tuple(map(F, p)) for p in minimum["coordinates_extended_precision"])
            upper = energy_upper(spec, points)
            upper_witnesses[n, rho] = upper

            subcluster = [max(-F(comb(n-k, 2)), baselines.get((n-k, rho), -F(comb(n-k, 2))))
                          for k in (1, 2, 3)]
            # Any valid lower bound is at most this certified witness upper
            # bound. The resulting caps are the most optimistic possible.
            ceilings = [upper_witnesses.get((n-k, rho), -F(comb(n-k, 2))) for k in (1, 2, 3)]
            level = n - 2 + upper - subcluster[0]
            universal_level = comb(n, 2) - 1 + upper
            r_min = spec.short_root_bracket(level).bounds()[0]
            universal_r_min = spec.short_root_bracket(universal_level).bounds()[0]
            r_min_ceiling = spec.short_root_bracket(n - 2 + upper - ceilings[0]).bounds()[1]
            cases = []
            for tau in TAUS:
                short, weak = root_brackets(spec, tau)
                r_short_lo, r_short_hi = short
                r_weak_lo, r_weak_hi = weak
                loss = 1 - tau
                caps = tuple((comb(n, 2) - comb(n-k, 2) + upper - subcluster[k-1]) // loss
                             for k in (1, 2, 3))
                optimistic_caps = tuple((comb(n, 2) - comb(n-k, 2) + upper - ceilings[k-1]) // loss
                                        for k in (1, 2, 3))
                geometry = d == 2 and r_weak_hi ** 2 < 2 * r_min ** 2
                cases.append({
                    "tau": float(tau), "max_weak_edges": min(comb(n, 2), (comb(n, 2) + upper) // loss),
                    "incident_caps": caps, "short_root_lower": str(r_short_lo), "short_root_upper": str(r_short_hi),
                    "weak_root_lower": str(r_weak_lo), "weak_root_upper": str(r_weak_hi),
                    "tier1_clears_short_root": r_min > r_short_hi,
                    "certified_tier1_clears_short_root": universal_r_min > r_short_hi,
                    "strong_geometry_applicable": geometry,
                    "optimistic_caps_match": caps == optimistic_caps,
                    "strong_geometry_ruled_out_at_tier1": d == 2 and r_weak_lo ** 2 >= 2 * r_min_ceiling ** 2,
                    "kissing_degree": kissing_degree(n, r_min, r_weak_hi) if geometry else None,
                })
            name = f"LJ{n}" if d == 2 else f"M{n}(rho={rho})"
            yield name, {
                "dimension": d, "n": n, "rho": int(rho) if rho is not None else None,
                "witness_energy_upper": str(upper), "subcluster_lower_assumptions": tuple(map(str, subcluster)),
                "conditional_tier1_r_min": str(r_min), "certified_tier1_r_min": str(universal_r_min),
                "cases": cases,
            }, spec, points, minimum["point_group"]


@lru_cache(maxsize=None)
def root_brackets(spec, tau):
    return tuple(interval.bounds() for interval in spec.weak_edge_root_brackets(tau))


@lru_cache(maxsize=None)
def check_directed_roots(spec, tau):
    with localcontext() as ctx:
        ctx.prec = 105
        margin = decimal(1 - tau).sqrt()
        u_short, u_weak = 1 + margin, 1 - margin
        if isinstance(spec, MorseSpec):
            short = max(Decimal(0), 1 - u_short.ln() / decimal(spec.rho))
            weak = 1 - u_weak.ln() / decimal(spec.rho)
        else:
            exponent = -Decimal(1) / 6
            short, weak = u_short ** exponent, u_weak ** exponent
    short_bounds, weak_bounds = root_brackets(spec, tau)
    assert short_bounds[0] <= F(short) <= short_bounds[1]
    assert weak_bounds[0] <= F(weak) <= weak_bounds[1]
    assert spec.weak_edge_roots(tau) == (short_bounds[1], weak_bounds[0])


def probe_c(targets):
    by_size = defaultdict(list)
    for _, target, *_ in targets:
        by_size[target["n"]].extend(target["cases"])

    parents = {0}
    censuses = {}
    for n in range(2, max(by_size) + 1):
        cases = by_size[n]
        exact_by_edges = burnside(n)
        # All n <= 8 parent classes also serve the later sizes. At n=9,
        # enumerate once for the six thresholds jointly. Burnside gives the
        # exact raw counts immediately even when enumeration is time-limited.
        maximum_degree = n - 1
        maximum_edges = max(case["max_weak_edges"] for case in cases) if n == 9 else comb(n, 2)
        budget = 40 if n == 9 else 5
        start = monotonic()
        graphs, complete = enumerate_graphs(n, parents, maximum_degree, maximum_edges, start + budget)
        computed = Counter(mask.bit_count() for mask in graphs)
        if complete:
            assert all(computed[m] == exact_by_edges[m] for m in range(maximum_edges + 1))
        elif n < 9:
            raise RuntimeError(f"parent graph census timed out at n={n}")
        parents = graphs
        features = Counter((g.bit_count(), *incident_maxima(n, g)) for g in graphs) if cases else {}
        for case in cases:
            m = case["max_weak_edges"]
            caps = case["incident_caps"]
            case["raw_burnside"] = sum(exact_by_edges[:m + 1])
            counts = [0, 0, 0]
            for (count, first, second, third), multiplicity in features.items():
                if count > m or first > caps[0]:
                    continue
                counts[0] += multiplicity
                if second > caps[1]:
                    continue
                counts[1] += multiplicity
                if third <= caps[2]:
                    counts[2] += multiplicity
            case_complete = complete or all(computed[j] == exact_by_edges[j] for j in range(m + 1))
            case["after_deletion_caps"] = counts if case_complete else None
            if not case_complete:
                case["after_deletion_lower_bounds"] = counts
                case["enumeration_status"] = ">100000 (aborted)" if sum(
                    computed[j] for j in range(m + 1)) > 100_000 else "aborted"
            else:
                case["enumeration_status"] = "complete"
            if case["strong_geometry_applicable"]:
                strong_count = sum(
                    strong_geometry(n, graph, case["kissing_degree"]) for graph in graphs
                    if graph.bit_count() <= m and all(a <= b for a, b in zip(incident_maxima(n, graph), caps))
                )
                case["after_strong_geometry"] = strong_count if case_complete else None
                if not case_complete:
                    case["after_strong_geometry_lower_bound"] = strong_count
            else:
                case["after_strong_geometry"] = None
        censuses[str(n)] = {
            "enumeration_seconds": round(monotonic() - start, 3),
            "enumerated_graphs": len(graphs), "complete_through_edges": maximum_edges if complete else None,
            "enumeration_budget_seconds": budget, "burnside_by_edges": exact_by_edges,
        }
    for _, target, *_ in targets:
        cases = target["cases"]

        def surviving(case):
            if case["strong_geometry_applicable"]:
                return case["after_strong_geometry"]
            if case["after_deletion_caps"] is not None:
                return case["after_deletion_caps"][-1]
            return None

        def surviving_lower_bound(case):
            exact = surviving(case)
            if exact is not None:
                return exact
            if case["strong_geometry_applicable"]:
                return case["after_strong_geometry_lower_bound"]
            return case["after_deletion_lower_bounds"][-1]

        known = [(surviving(case), case["tau"]) for case in cases if surviving(case) is not None]
        best_case = min(known) if known else None
        if best_case is not None and all(
            (surviving_lower_bound(case), case["tau"]) >= best_case for case in cases
        ):
            target["best_surviving_count"], target["optimal_tau"] = best_case
        else:
            target["best_surviving_count"] = target["optimal_tau"] = None
        if target["dimension"] == 2 and target["n"] in (8, 9):
            if best_case is not None and best_case[0] <= GRAPH_GATE:
                gate = "passes"
            elif all(surviving_lower_bound(case) > GRAPH_GATE for case in cases):
                gate = "fails"
            else:
                gate = "undetermined"
            target["graph_count_gate"] = gate
            target["unconditional_gate_upper_bound"] = min(c["raw_burnside"] for c in cases)
            target["gate_certified_with_tier1"] = (
                target["unconditional_gate_upper_bound"] <= GRAPH_GATE
                or all(c["optimistic_caps_match"] and c["strong_geometry_ruled_out_at_tier1"]
                       and surviving_lower_bound(c) > GRAPH_GATE for c in cases)
            )
    return censuses


@lru_cache(maxsize=12)
def graph_edge_actions(n, mask):
    adjacency = adjacency_rows(n, mask)
    degrees = tuple(row.bit_count() for row in adjacency)
    edge_pairs = np.array(edges(n))

    def extend(permutation, free):
        i = len(permutation)
        if i == n:
            yield permutation
            return
        for target in vertices(free):
            if degrees[i] == degrees[target] and all(
                ((adjacency[i] >> j) ^ (adjacency[target] >> other)) & 1 == 0
                for j, other in enumerate(permutation)
            ):
                yield from extend(permutation + (target,), free ^ (1 << target))

    perms = np.array(list(extend((), (1 << n) - 1)), dtype=np.intp)
    lookup = np.zeros((n, n), dtype=np.intp)
    lookup[edge_pairs[:, 0], edge_pairs[:, 1]] = np.arange(len(edge_pairs))
    lookup += lookup.T
    return perms, lookup[perms[:, edge_pairs[:, 0]], perms[:, edge_pairs[:, 1]]]


def reference_orbits_ordered(points, mask):
    n, d = points.shape
    points = points - points.mean(axis=0)
    assert np.linalg.matrix_rank(points) == d
    pairs = np.array(edges(n))
    distances = np.linalg.norm(points[pairs[:, 0]] - points[pairs[:, 1]], axis=1)
    perms, actions = graph_edge_actions(n, mask)
    distance_images = distances[actions]
    orthogonal_perms = perms[np.max(np.abs(distance_images - distances), axis=1) <= SYMMETRY_TOL]
    transform = np.einsum("di,pij->pdj", np.linalg.pinv(points), points[orthogonal_perms])
    assert np.max(np.abs(transform @ transform.transpose(0, 2, 1) - np.eye(d))) <= SYMMETRY_TOL
    proper = int(np.count_nonzero(np.linalg.det(transform) > 0))
    improper = len(transform) - proper
    # T6-A weak-edge order chain, plus the first available strong anchor.
    order = []
    stabilizer = actions
    for edge in vertices(mask):
        orbit = np.unique(stabilizer[:, edge])
        order.extend((edge, int(other)) for other in orbit if edge != other)
        stabilizer = stabilizer[stabilizer[:, edge] == edge]
    for edge in range(len(pairs)):
        if (mask >> edge) & 1:
            continue
        orbit = np.unique(stabilizer[:, edge])
        if len(orbit) > 1:
            order.extend((edge, int(other)) for other in orbit if edge != other)
            break

    valid = np.ones(len(actions), dtype=bool)
    for e, f in order:
        valid &= distance_images[:, e] >= distance_images[:, f] - SYMMETRY_TOL
    by_distance = np.argsort(distances)
    shell = np.empty(len(distances), dtype=int)
    value, count = -np.inf, -1
    for e in by_distance:
        if distances[e] - value > SYMMETRY_TOL:
            value, count = distances[e], count + 1
        shell[e] = count
    vectors = np.unique(shell[actions[valid]], axis=0)
    copies = len(np.unique(shell[actions], axis=0))
    assert len(actions) % len(transform) == 0 and copies == len(actions) // len(transform)
    assert len(vectors) > 0
    return {
        "proper_isometries": proper, "improper_isometries": improper,
        "weak_graph_automorphisms": len(actions), "reference_copies_before_order": copies,
        "reference_orbits_ordered": len(vectors), "order_inequalities": len(order),
    }


def probe_d(targets):
    for _, target, spec, points, group in targets:
        target["survey_point_group"] = group
        n = target["n"]
        witness_q = [sum((a - b) ** 2 for a, b in zip(points[i], points[j], strict=True))
                     for i, j in edges(n)]
        witness_energies = [spec.energy_interval(Interval.rational(q)).bounds() for q in witness_q]
        position = np.array(points, dtype=float)
        for tau, case in zip(TAUS, target["cases"], strict=True):
            check_directed_roots(spec, tau)
            assert all(lo >= -tau or hi < -tau for lo, hi in witness_energies)
            mask = sum(1 << e for e, (lo, _) in enumerate(witness_energies) if lo >= -tau)
            assert mask.bit_count() <= case["max_weak_edges"]
            assert all(a <= b for a, b in zip(incident_maxima(n, mask), case["incident_caps"]))
            case["witness_weak_edges"] = mask.bit_count()
            case["reference"] = reference_orbits_ordered(position, mask)
    return {"directed_root_pairs_checked": check_directed_roots.cache_info().currsize,
            "candidate_minima": len(targets), "thresholds_per_minimum": len(TAUS)}


def main():
    if not sys.dont_write_bytecode or not __debug__:
        raise SystemExit("Run with python -B and assertions enabled")
    start = monotonic()
    sys.meta_path.insert(0, NoClarabel())
    assert_no_clarabel()
    survey = json.loads(HERE.joinpath("landscape_survey.json").read_text())
    targets = list(survey_targets(survey))
    a = probe_a()
    print("A", a["violations"], flush=True)
    b = probe_b()
    print("B", {d: values["violations"] for d, values in b.items()}, flush=True)
    c = probe_c(targets)
    print("C", {n: (s["enumerated_graphs"], s["enumeration_seconds"]) for n, s in c.items()}, flush=True)
    d = probe_d(targets)
    assert_no_clarabel()
    report = {
        "method": {
            "witness_upper": "160-bit outward-rounded energy on the survey's exact rational coordinates",
            "conditional_subcluster_lower": "Survey minimum minus 1e-12 where available, bounded below by the exact pair floor. These survey minima are numerical estimates. The triangle and tetrahedron bases and all smaller subclusters use exact pair floors.",
            "tier1_bound": "Invert V(r**2) <= n-2+U-L_(n-1) on the short branch. The certified variant uses only the exact pair floor for L_(n-1).",
            "graph_filter": "Under the listed subcluster assumptions, apply incident caps cumulatively for k=1,2,3; add the 2D strong-graph filters only when the directed distance bounds imply the requisite cutoff.",
            "threshold_selection": "Minimize the survivor count, breaking ties by smaller tau. Record short-root clearance separately.",
            "certified_graph_gate": "The raw census is a certified upper count. A matching optimistic cap uses the certified witness upper ceiling on every possible subcluster lower bound. When even its Tier-1 radius cannot activate strong geometry, that count lower-bounds what those filters can achieve.",
            "reference": "Numerical distance-shell automorphisms with proper and improper orthogonal actions. Use the weak order chain and the first strong anchor, and count distinct surviving labeled distance vectors.",
            "symmetry_tolerance": SYMMETRY_TOL,
        },
        "probe_a": a, "probe_b": b, "probe_c_burnside": c, "probe_d": d,
        "probe_c_and_d_targets": {name: target for name, target, *_ in targets},
        "runtime": {"seconds": round(monotonic() - start, 3), "processes": 1,
                    "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                    "thread_limits": {key: os.environ[key] for key in THREAD_LIMITS}},
    }
    HERE.joinpath("feasibility_probe.json").write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    for name, target, *_ in targets:
        tau = target["optimal_tau"]
        case = next((c for c in target["cases"] if c["tau"] == tau), None)
        print(name, "tau", tau, "survivors", target["best_surviving_count"],
              "tier1_short_clear", case["tier1_clears_short_root"] if case else None,
              "ordered_orbits", case["reference"]["reference_orbits_ordered"] if case else None,
              "gate", target.get("graph_count_gate", "n/a"), flush=True)
    print("runtime", report["runtime"], flush=True)
    if any(a["violations"].values()) or any(sum(record["violations"].values()) for record in b.values()):
        raise SystemExit("probe found violations")


if __name__ == "__main__":
    main()
