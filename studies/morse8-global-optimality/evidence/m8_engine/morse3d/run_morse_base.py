"""Construct the two inductive Morse base ladders and verify their archives."""

import argparse
from collections.abc import Mapping, MutableMapping
from concurrent.futures import ProcessPoolExecutor, as_completed
from contextlib import nullcontext
from dataclasses import asdict, replace
import fcntl
from fractions import Fraction as F
from functools import lru_cache
import gzip
import heapq
from io import TextIOWrapper
from itertools import accumulate, combinations, permutations
import json
from math import comb
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from traceback import print_exc
from warnings import catch_warnings, filterwarnings

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results_base"
THREADS = {name: "1" for name in
           ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS")}
os.environ.update(THREADS)
sys.path.insert(0, str(HERE.parents[3]))
# Exact dual bounds can accumulate thousands of decimal digits in their denominators.
if 0 < sys.get_int_max_str_digits() < 100_000:
    sys.set_int_max_str_digits(100_000)

from Conjectures.MorseAnd2DLJ.m8_engine.core import (
    branch_and_bound as branch, census, localization, relaxation_sdp as sdp,
)
from Conjectures.MorseAnd2DLJ.m8_engine.core.branch_and_bound import (
    SearchState, branch_and_bound, write_exclusion_tree,
)
from Conjectures.MorseAnd2DLJ.m8_engine.core.interval160 import Interval
from Conjectures.MorseAnd2DLJ.m8_engine.core.potentials import MorseSpec, ScalarEnvelope
from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import (
    BoxModelSpec, CertArchiveSpec, CertNode, ExactRow, InstanceSpec, SeparationResult,
)
from Conjectures.MorseAnd2DLJ.m8_engine.core.separation import prove_separation

RHOS = (6, 3)
SIZES = (5, 6, 7)
START_BOUNDS = {2: F(-1), 3: F(-3), 4: F(-6)}
POINT_GROUPS = {5: "D3h", 6: "Oh", 7: "D5h"}
SCALE = 10**9


def require(condition, message):
    if not condition:
        raise ValueError(message)


def round_down(value):
    return F((value * SCALE).__floor__(), SCALE)


def critical_energy(krawczyk, potential):
    gauge = localization.Gauge(krawczyk["d"], krawczyk["n"],
                               krawczyk["anchor"], krawczyk["reflection"])
    critical = tuple(Interval.rational(F(lo), F(hi))
                     for lo, hi in krawczyk["critical_box"])
    return localization._energy(gauge.points(critical), potential)


def witness_mask(points, potential, tau):
    distances = localization._exact_q(localization._coordinates(points))
    mask = 0
    for edge, distance in enumerate(distances):
        lo, hi = potential.energy_interval(Interval.rational(distance)).bounds()
        require(hi < -tau or lo > -tau, "unresolved witness weak edge")
        if lo > -tau:
            mask |= 1 << edge
    return mask


def canonical_witness(points, potential, tau):
    n = len(points)
    pairs = census.edges(n)
    index = {edge: i for i, edge in enumerate(pairs)}
    mask = witness_mask(points, potential, tau)
    target = census.canonical(n, mask)[0]
    if target == mask:
        return points, target
    for permutation in permutations(range(n)):
        if census._relabel(mask, permutation, pairs, index) == target:
            return [points[i] for i in sorted(range(n), key=permutation.__getitem__)], target
    raise RuntimeError("canonical graph has no relabeling")


def weak_edge_limit(n, upper, tau):
    # k weak pairs force E >= -choose(n, 2) + k(1 - tau).
    return min(comb(n, 2), ((upper + comb(n, 2)) / (1 - tau)).__floor__())


def separation_json(result):
    return {key: str(value) if isinstance(value, F) else value
            for key, value in asdict(result).items()}


def read_separation(row):
    return SeparationResult(F(row["r_min"]), F(row["diameter"]), row["tier"],
                            F(row["short_root_upper"]), F(row["weak_root_lower"]),
                            F(row["weak_root_upper"]), tuple(row["certificates"]))


def deletion_json(exclusions):
    return [[mask, order, list(vertices), incident, str(lower)]
            for mask, order, vertices, incident, lower in exclusions]


def case_path(rho, n):
    return RESULTS / f"rho{rho}" / f"M{n}"


def candidate_root(instance, mask):
    return BoxModelSpec(instance, mask, sdp.initial_box(instance, mask), {},
                        order=localization.strong_anchor_orders(instance.n, mask))


def priority_order(n, mask, priority):
    group = localization._graph_actions(n, mask)
    order = []
    for e in priority:
        order.extend((e, f) for f in sorted({action[e] for action in group} - {e}))
        group = tuple(action for action in group if action[e] == e)
    return tuple(order)


@lru_cache(maxsize=1)
def _localization_model(instance, mask, box, order):
    model = sdp.make_model(instance, mask, box, is_stationary=True, symmetry=False,
                           order=order, order_rlt=True, force_rows=True)
    ceiling = ExactRow(sdp.energy_objective(model), instance.U, "sublevel_energy")
    return replace(model, inequalities=(*model.inequalities, ceiling))


def localization_model(root, box):
    return _localization_model(root.instance, root.weak_mask, box, root.order)


def atomic_archive(path, writer):
    with TemporaryDirectory(dir=path.parent) as stage:
        temp = Path(stage) / path.name
        with temp.open("wb") as output:
            writer(output)
        os.replace(temp, path)


def exclusion_paths(directory, mask):
    return tuple(directory / f"{mask}{suffix}.json.gz" for suffix in ("", ".force", ".moment"))


def moment_exclusion_bound(instance, mask, receipt):
    """Check a scalar lower support and sum it using the rank-d distance moment."""
    require(mask == 0 and instance.potential_kind == "morse", "moment proof requires an all-strong graph")
    potential = MorseSpec(instance.rho)
    box = sdp.initial_box(instance, mask)
    lo, hi = box[0]
    edges = len(box)
    moment = edges * sdp.distance_moment_coeff(instance.d, instance.n)
    curvature, mean, floor = (F(receipt[key]) for key in ("curvature", "mean", "floor"))
    slices = receipt["slices"]
    require(curvature > 0 and lo <= mean <= hi and type(slices) is int and slices > 0,
            "invalid scalar moment parameters")
    # Subtract the supporting quadratic. Its negative part is concave,
    # so the two interval endpoints bound it from below.
    def correction(q):
        return curvature * q * (2 * moment * mean - q)

    step = (hi - lo) / slices
    for j in range(slices):
        a, b = lo + j * step, lo + (j + 1) * step
        lower = potential.energy_range(a, b)[0] + min(correction(a), correction(b))
        require(lower >= floor, "scalar moment support crosses the Morse potential")
    # E[q^2] >= moment E[q]^2 and (E[q]-mean)^2 >= 0.
    return edges * (floor - curvature * moment * mean**2)


def exclude_all_strong_morse7(instance, path):
    receipt = {"curvature": "31/8", "mean": "229/200", "floor": "203/40", "slices": 1024}
    lower = moment_exclusion_bound(instance, 0, receipt)
    require(lower > instance.U, "scalar moment bound does not exclude the all-strong graph")
    record = {"archive": CertArchiveSpec("exclusion", 0, 1).to_json(),
              "instance": branch._instance_json(instance), "mask": 0,
              "node": CertNode(0, "dual", certificate="0").to_json(),
              "receipt": receipt, "lower": str(lower)}

    def write(output):
        with gzip.GzipFile(fileobj=output, mode="wb", mtime=0) as compressed:
            compressed.write(json.dumps(record, separators=(",", ":")).encode())

    atomic_archive(path, write)
    print(f"{path.parent.parent.name}/{path.parent.name}: excluded 0 by scalar moment, "
          f"lower bound {lower}", flush=True)


def force_model(instance, mask, box, order, cuts, lower=None, integrated_pairs=False):
    model = sdp.make_model(instance, mask, box, is_stationary=True, symmetry=False,
                           order=order, order_rlt=True, rank_cuts=cuts, force_rows=True)
    if lower is not None:
        model = with_subcluster_rows(model, lower)
    return with_integrated_pair_rows(model) if integrated_pairs else model


def with_subcluster_rows(model, lower):
    instance = model.instance
    indices = {edge: e for e, edge in enumerate(census.edges(instance.n))}
    extra_rows = []
    for size in range(max(2, instance.n - 3), instance.n):
        if lower[size] <= -comb(size, 2):
            continue
        for vertices in combinations(range(instance.n), size):
            terms = {i: -a for pair in combinations(vertices, 2)
                     for i, a in sdp._energy_terms(model.variables, indices[pair])}
            extra_rows.append(ExactRow(terms, -lower[size], "induced_subcluster_energy"))
    return replace(model, inequalities=(*model.inequalities, *extra_rows))


@lru_cache(maxsize=4096)
def integrated_pair_envelopes(potential, lo, hi):
    """Use interval bounds inside the Taylor remainder at each endpoint."""
    slices = 32
    step = (hi - lo) / slices
    grid = tuple(lo + i * step for i in range(slices + 1))
    # In squared-distance coordinates f' = a/2 and f'' = b/4.
    curvature = [potential.radial_hessian_intervals(Interval.rational(a, b))[-1].bounds()[0] / 4
                 for a, b in zip(grid, grid[1:])]
    weights = tuple(F(2 * (slices - i) - 1, 2 * slices**2) for i in range(slices))
    envelopes = []
    for pivot, path, side in ((lo, curvature, 0), (hi, reversed(curvature), 1)):
        point = Interval.rational(pivot)
        f = potential.energy_interval(point).bounds()[0]
        slope = (potential.radial_hessian_intervals(point)[0] / 2).bounds()[side]
        lower = sum(a * w for a, w in zip(accumulate(path, min), weights, strict=True))
        coeff = (f - slope * pivot + lower * pivot**2, slope - 2 * lower * pivot, lower)
        envelopes.append(ScalarEnvelope("energy", "q", "lower", coeff))
    if lo < 1:
        # Convexity of u gives f(q)+1 >= (rho/2)^2 max(1-q, 0)^2.
        alpha = (potential.rho / 2)**2
        for center in (lo, (lo + min(hi, F(1))) / 2):
            slope = 2 * alpha * (center - 1)
            offset = -1 + alpha * (1 - center)**2 - slope * center
            envelopes.append(ScalarEnvelope("energy", "q", "lower", (offset, slope, F(0))))
    return tuple(envelopes)


def with_integrated_pair_rows(model):
    potential = MorseSpec(model.instance.rho)
    rows = tuple(sdp.exact_row(model, e, envelope)
                 for e, (lo, hi) in enumerate(model.box)
                 for envelope in integrated_pair_envelopes(potential, lo, hi))
    return replace(model, inequalities=(*model.inequalities, *rows))


@lru_cache(maxsize=2048)
def interval_pair_moment_floor(potential, lo, hi, linear, quadratic):
    def correction(q):
        return -linear * q - quadratic * q**2

    lower = None
    slices = 256
    step = (hi - lo) / slices
    pivot = -linear / (2 * quadratic) if quadratic else lo
    for i in range(slices):
        a, b = lo + i * step, lo + (i + 1) * step
        offset = min(correction(a), correction(b))
        if a < pivot < b:
            offset = min(offset, correction(pivot))
        value = potential.energy_range(a, b)[0] + offset
        lower = value if lower is None else min(lower, value)
    return lower


@lru_cache(maxsize=1024)
def pair_energy_grid(potential, lo, hi):
    slices = 32
    step = (hi - lo) / slices
    points = tuple(lo + i * step for i in range(slices + 1))
    values = tuple(potential.energy_interval(Interval.rational(q)).bounds()[0] for q in points)
    curvature = tuple(potential.radial_hessian_intervals(Interval.rational(a, b))[-1].bounds()[1] / 4
                      for a, b in zip(points, points[1:]))
    return points, values, curvature


def pair_moment_floor(potential, lo, hi, linear, quadratic):
    points, values, curvature = pair_energy_grid(potential, lo, hi)
    adjusted = tuple(value - linear * q - quadratic * q**2
                     for q, value in zip(points, values, strict=True))
    # An upper bound on the remainder's second derivative bounds how far
    # its graph can fall below the straight chord joining the endpoints.
    weight = ((hi - lo) / (len(points) - 1))**2 / 8
    return min(min(a, b) - weight * max(F(0), bound - 2 * quadratic)
               for a, b, bound in zip(adjusted, adjusted[1:], curvature))


def with_pair_moment_rows(model, supports):
    potential = MorseSpec(model.instance.rho)
    rows = []
    for e, raw_constant, raw_linear, raw_quadratic, *support in supports:
        require(type(e) is int and 0 <= e < len(model.box), "pair support edge outside the box")
        constant, linear, quadratic = map(F, (raw_constant, raw_linear, raw_quadratic))
        lo, hi = model.box[e]
        a, b = tuple(map(F, support)) if support else (lo, hi)
        require(0 < a <= lo <= hi <= b, "pair support does not cover the model interval")
        require(constant <= pair_moment_floor(potential, a, b, linear, quadratic)
                or constant <= interval_pair_moment_floor(potential, a, b, linear, quadratic),
                "moment polynomial crosses the exact Morse potential")
        envelope = ScalarEnvelope("energy", "q", "lower", (constant, linear, quadratic))
        rows.append(sdp.exact_row(model, e, envelope))
    return replace(model, inequalities=(*model.inequalities, *rows))


def propose_pair_moment_rows(model, primal):
    """Propose lower supports at the current scalar lifted moments."""
    import numpy as np
    from scipy.optimize import linprog

    potential = MorseSpec(model.instance.rho)
    variables = model.variables
    lift = sdp._lift_indices(len(model.box))
    supports = []
    with catch_warnings():
        filterwarnings("ignore", message="Unrecognized options detected")
        for e, (lo, hi) in enumerate(model.box):
            value = sum(float(a) * primal[i] for i, a in sdp._energy_terms(variables, e))
            mean = primal[variables["s"][e]]
            square = primal[variables["W"][lift[e, e]]]
            grid = np.linspace(float(lo), float(hi), 65)
            u = np.exp(float(potential.rho) * (1 - np.sqrt(grid)))
            sampled = np.array([np.ones_like(grid), grid, grid**2]).T
            fit = linprog([-1, -mean, -square], A_ub=sampled, b_ub=(u - 1)**2 - 1,
                          bounds=[(-100, 100)]*3, options={"threads": 1})
            if not fit.success or -fit.fun < value + 0.002:
                continue
            linear, quadratic = (F(round(float(x) * 2**20), 2**20) for x in fit.x[1:])
            floor = pair_moment_floor(potential, lo, hi, linear, quadratic)
            constant = F((floor * 2**40).__floor__(), 2**40)
            if float(constant) + float(linear) * mean + float(quadratic) * square > value + 1e-7:
                supports.append([e, str(constant), str(linear), str(quadratic), str(lo), str(hi)])
    return supports


@lru_cache(maxsize=512)
def morse_lift_grid(potential, lo, hi):
    slices = 32
    step = (hi - lo) / slices
    points = tuple(lo + i * step for i in range(slices + 1))
    rho = potential.rho
    values, curvature = [], []
    for point in points:
        q = Interval.rational(point)
        r = q.sqrt()
        u = potential.u_interval(q)
        w = u.square()
        gamma = (w - u) / r
        values.append(tuple(value.bounds() for value in (q, q.square(), u, w, gamma, q * gamma)))
    for a, b in zip(points, points[1:]):
        q = Interval.rational(a, b)
        r = q.sqrt()
        u = potential.u_interval(q)
        w = u.square()
        h = w - u
        first, second = rho * (u - 2 * w), rho**2 * (4 * w - u)
        inverse, square, cube, fourth, fifth = (r.inverse_power(i) for i in range(1, 6))
        gamma = (second * cube - 3 * first * fourth + 3 * h * fifth) / 4
        virial = (second * inverse + first * square - h * cube) / 4
        curvature.append(((F(0), F(0)), (F(2), F(2)),
                          (u * (rho * cube + rho**2 * square) / 4).bounds(),
                          (w * (2 * rho * cube + 4 * rho**2 * square) / 4).bounds(),
                          gamma.bounds(), virial.bounds()))
    return values, curvature, step**2 / 8


def morse_lift_upper(potential, lo, hi, coefficients):
    values, curvature, error = morse_lift_grid(potential, lo, hi)
    endpoints = [sum(c * interval[c > 0] for c, interval in zip(coefficients, row, strict=True))
                 for row in values]
    derivatives = [sum(c * interval[c < 0] for c, interval in zip(coefficients, row, strict=True))
                   for row in curvature]
    return max(max(a, b) - error * min(F(0), second)
               for a, b, second in zip(endpoints, endpoints[1:], derivatives))


def morse_lift_columns(model, edge):
    variables = model.variables
    diagonal = sdp._lift_indices(len(model.box))[edge, edge]
    return (variables["s"][edge], variables["W"][diagonal], variables["u"][edge],
            variables["w"][edge], variables["gamma"][edge], variables["tau"][edge])


def with_morse_lift_rows(model, cuts):
    potential = MorseSpec(model.instance.rho)
    rows = []
    for edge, parameters, ceiling, a, b in cuts:
        require(type(edge) is int and 0 <= edge < len(model.box), "lift support edge outside the box")
        lo, hi = model.box[edge]
        a, b, rhs = F(a), F(b), F(ceiling)
        require(0 < a <= lo <= hi <= b, "lift support does not cover the model interval")
        coefficients = tuple(map(F, parameters))
        require(rhs >= morse_lift_upper(potential, a, b, coefficients),
                "lift ceiling crosses the exact Morse curve")
        terms = dict(zip(morse_lift_columns(model, edge), coefficients, strict=True))
        rows.append(ExactRow(terms, rhs, "morse_lift_hull"))
    return replace(model, inequalities=(*model.inequalities, *rows))


def inherited_pair_rows(cuts, kind, box):
    rows = []
    for cut in cuts:
        if cut["kind"] != kind:
            continue
        for row in cut["supports"]:
            lo, hi = box[row[0]]
            if F(row[-2]) <= lo <= hi <= F(row[-1]):
                rows.append(row)
    return rows


def propose_morse_lift_rows(model, primal):
    """Separate a numerical lifted pair from the curve's convex hull."""
    import numpy as np
    from scipy.optimize import linprog

    potential = MorseSpec(model.instance.rho)
    scales = np.array([1, .33, .5, .36, .45, .45])
    cuts = []
    with catch_warnings():
        filterwarnings("ignore", message="Unrecognized options detected")
        for e, (lo, hi) in enumerate(model.box):
            q = np.linspace(float(lo), float(hi), 65)
            u = np.exp(float(potential.rho) * (1 - np.sqrt(q)))
            w = u**2
            gamma = (w - u) / np.sqrt(q)
            samples = np.column_stack((q, q**2, u, w, gamma, q * gamma)) * scales
            observed = np.array([primal[i] for i in morse_lift_columns(model, e)])
            fit = linprog(np.r_[-observed * scales, 1],
                          A_ub=np.column_stack((samples, -np.ones(len(q)))), b_ub=np.zeros(len(q)),
                          bounds=[(-1, 1)] * len(scales) + [(None, None)], options={"threads": 1})
            if not fit.success or fit.fun > -.00045:
                continue
            coefficients = tuple(F(round(float(c) * 2**18), 2**18) for c in fit.x[:-1] * scales)
            upper = morse_lift_upper(potential, lo, hi, coefficients)
            rhs = F((upper * 2**40).__ceil__(), 2**40)
            value = sum(float(c) * point for c, point in zip(coefficients, observed, strict=True))
            if value > float(rhs) + .00002:
                cuts.append([e, list(map(str, coefficients)), str(rhs), str(lo), str(hi)])
    return cuts


@lru_cache(maxsize=4)
def triangle_edges(n):
    index = {pair: i for i, pair in enumerate(census.edges(n))}
    return tuple(tuple(index[pair] for pair in combinations(vertices, 2))
                 for vertices in combinations(range(n), 3))


def contract_geometry(n, box, order):
    """Tighten squared-distance support by exact order and triangle inequalities."""
    for _ in range(4):
        ordered = localization._clip_order(box, order)
        if ordered is None:
            return None
        radial = [Interval.rational(lo, hi).sqrt().bounds() for lo, hi in ordered]
        lower = [lo for lo, _ in radial]
        upper = [hi for _, hi in radial]
        for triangle in triangle_edges(n):
            for e in triangle:
                f, g = (j for j in triangle if j != e)
                lower[e] = max(lower[e], lower[f] - upper[g], lower[g] - upper[f])
                upper[e] = min(upper[e], upper[f] + upper[g])
        narrowed = tuple((max(lo, a**2), min(hi, b**2))
                         for (lo, hi), a, b in zip(ordered, lower, upper, strict=True))
        if any(lo > hi for lo, hi in narrowed):
            return None
        if narrowed == box:
            return narrowed
        box = narrowed
    return box


@lru_cache(maxsize=4)
def anchor_edge_orders(n):
    pairs = census.edges(n)
    index = {pair: e for e, pair in enumerate(pairs)}
    edge_orders = []
    for anchors in combinations(range(n), 4):
        labels = (*anchors, *(v for v in range(n) if v not in anchors))
        edge_orders.append(tuple(index[tuple(sorted((labels[i], labels[j])))] for i, j in pairs))
    return tuple(edge_orders)


def contract_rank(n, box, order):
    """Recover distances in each nonsingular four-anchor chart in dimension three."""
    support = list(box)
    gauge = localization.Gauge(3, n, 3, 1)
    for action in anchor_edge_orders(n):
        try:
            coordinates = localization.gauge_coordinates(tuple(support[e] for e in action), gauge)
        except ValueError:
            continue
        enclosures = localization._q(gauge.points(coordinates))
        for e, interval in zip(action, enclosures, strict=True):
            a, b = interval.bounds()
            lo, hi = support[e]
            support[e] = max(lo, a), min(hi, b)
            if support[e][0] > support[e][1]:
                return None
    return localization._clip_order(tuple(support), order)


@lru_cache(maxsize=4)
def radon_partitions(n):
    index = {pair: e for e, pair in enumerate(census.edges(n))}
    subsets = []
    for vertices in combinations(range(n), 5):
        partitions = []
        for size in (1, 2):
            for a in combinations(vertices, size):
                b = tuple(v for v in vertices if v not in a)
                left = tuple(index[pair] for pair in combinations(a, 2))
                right = tuple(index[pair] for pair in combinations(b, 2))
                across = tuple(index[tuple(sorted((i, j)))] for i in a for j in b)
                partitions.append((left, right, across, F(size - 1, 2 * size),
                                   F(len(b) - 1, 2 * len(b))))
        subsets.append(tuple(partitions))
    return tuple(subsets)


def contract_radon(n, box, order):
    """Use an intersecting convex-hull partition for every five vertices."""
    # Five points in R^3 are affinely dependent. Splitting coefficients
    # by sign gives two barycenters at the same point. The cross mean of
    # squared distances then equals the sum of the two within variances.
    # For p weights the variance is at most (p - 1)/(2p) times the
    # largest within distance squared, by the sum-of-squares inequality.
    support = list(box)
    for partitions in radon_partitions(n):
        alternatives = []
        for left, right, across, a, b in partitions:
            left_upper = max((support[i][1] for i in left), default=F(0)) * a
            right_upper = max(support[i][1] for i in right) * b
            cross_lower = min(support[i][0] for i in across)
            maximum = left_upper + right_upper
            if maximum < cross_lower:
                continue
            lows, highs = {}, {}
            for group, weight, other in ((left, a, right_upper), (right, b, left_upper)):
                if group:
                    needed = (cross_lower - other) / weight
                    possible = [i for i in group if support[i][1] >= needed]
                    if len(possible) == 1:
                        lows[possible[0]] = needed
            possible = [i for i in across if support[i][0] <= maximum]
            if len(possible) == 1:
                highs[possible[0]] = maximum
            alternatives.append((lows, highs))
        if not alternatives:
            return None
        common_lows = set.intersection(*(set(lo) for lo, _ in alternatives))
        common_highs = set.intersection(*(set(hi) for _, hi in alternatives))
        for i in common_lows | common_highs:
            lo, hi = support[i]
            if i in common_lows:
                lo = max(lo, min(bounds[i] for bounds, _ in alternatives))
            if i in common_highs:
                hi = min(hi, max(bounds[i] for _, bounds in alternatives))
            if lo > hi:
                return None
            support[i] = lo, hi
    return localization._clip_order(tuple(support), order)


@lru_cache(maxsize=128)
def radial_sublevel(potential, level):
    short, long = potential.weak_edge_root_brackets(level)
    return short.bounds()[0] ** 2, long.bounds()[1] ** 2


def restrict_short_distance(box, short_cut):
    if short_cut is None:
        return box
    cut = short_cut**2
    return None if any(hi < cut for _, hi in box) else tuple((max(lo, cut), hi) for lo, hi in box)


def sublevel_support(model, previous_bound, short_cut=None):
    """Enclose all distances subject to the energy ceiling and vertex deletion."""
    instance = model.instance
    potential = MorseSpec(instance.rho)
    pairs = census.edges(instance.n)
    box = restrict_short_distance(model.box, short_cut)
    if box is None:
        return None
    star_budget = instance.U - previous_bound
    for _ in range(3):
        box = contract_geometry(instance.n, box, model.order)
        if box is None:
            return None
        energy = []
        stars = [F(0) for _ in range(instance.n)]
        for e, ((lo, hi), (i, j)) in enumerate(zip(box, pairs, strict=True)):
            value = potential.energy_range(lo, hi)[0]
            if model.weak_mask >> e & 1:
                value = max(value, -instance.tau)
            energy.append(value)
            stars[i] += value
            stars[j] += value
        total = sum(energy)
        if total > instance.U or any(value > star_budget for value in stars):
            return None
        narrowed = []
        for (lo, hi), (i, j), value in zip(box, pairs, energy, strict=True):
            allowed = value + min(instance.U - total, star_budget - stars[i], star_budget - stars[j])
            if allowed < -1:
                return None
            if allowed == -1:
                lo, hi = max(lo, F(1)), min(hi, F(1))
            elif allowed < 0:
                level = min(63, (-64 * allowed).__floor__())
                if level:
                    low, high = radial_sublevel(potential, F(level, 64))
                    lo, hi = max(lo, low), min(hi, high)
            if lo > hi:
                return None
            narrowed.append((lo, hi))
        narrowed = tuple(narrowed)
        if narrowed == box:
            break
        box = narrowed
    return box


def contracted_distance_model(objective, previous_bound, lower=None, integrated_pairs=False,
                              short_cut=None, radon=False):
    model, terms, offset = objective
    box = sublevel_support(model, previous_bound, short_cut)
    if box is not None and lower is not None:
        box = contract_rank(model.instance.n, box, model.order)
    if box is not None and radon:
        box = contract_radon(model.instance.n, box, model.order)
    if box is None or branch._invalid_order(box, model.order):
        return None
    if box == model.box and lower is None and not integrated_pairs:
        return objective
    reference = tuple(F(terms.get(column, 0)) / 2 for column in model.variables["s"])
    base = localization_model(model, box)
    if lower is not None:
        base = with_subcluster_rows(base, lower)
    if integrated_pairs:
        base = with_integrated_pair_rows(base)
    contracted = sdp.distance_model(base, reference)
    require(contracted[1:] == (terms, offset), "distance objective changed under support contraction")
    return contracted


def check_candidate_dual(kind, objective, proof, previous_bound, *, replay=False, audit=None,
                         lower=None, short_cut=None):
    checker = localization.replay_sdp_objective if replay else localization.check_sdp_proposal
    if "sublevel_contraction" not in proof:
        if audit is not None:
            audit(objective[0])
        return checker(kind, objective, proof)
    require(kind == "distance" and proof["sublevel_contraction"] is True,
            "unexpected sublevel support receipt")
    inductive = proof.get("inductive_rows") is True
    require(not inductive or lower is not None, "missing proved subcluster bounds")
    declared = F(proof["certified_r_min"]) if "certified_r_min" in proof else None
    require(declared is None or declared == short_cut, "missing verified stronger separation")
    contracted = contracted_distance_model(objective, previous_bound, lower if inductive else None,
                                          proof.get("integrated_pairs") is True, declared,
                                          proof.get("radon_geometry") is True)
    receipt = proof["receipt"]
    if contracted is None:
        require(receipt is None, "empty sublevel support must have an analytic receipt")
        return None
    require(receipt is not None, "missing dual for nonempty sublevel support")
    if "pair_moment_support" in proof:
        model, terms, offset = contracted
        contracted = (with_pair_moment_rows(model, proof["pair_moment_support"]), terms, offset)
    if "morse_lift_support" in proof:
        model, terms, offset = contracted
        contracted = (with_morse_lift_rows(model, proof["morse_lift_support"]), terms, offset)
    if audit is not None:
        audit(contracted[0])
    return checker(kind, contracted, receipt)


def exclusion_support(instance, mask, box, order, *, rank=False, prior=None, short_cut=None, radon=False):
    n = instance.n
    restricted = restrict_short_distance(box, short_cut)
    support = None if restricted is None else contract_geometry(n, restricted, order)
    if support is not None and prior is not None:
        root = BoxModelSpec(instance, mask, support, {}, order=order)
        support = sublevel_support(root, prior[n - 1])
    if support is not None and rank:
        support = contract_rank(n, support, order)
    if support is not None and radon:
        support = contract_radon(n, support, order)
    return support


def advance_force_exclusion(state, steps, seconds, deadline, lower=None, short_cut=None):
    """Advance a standard checkpoint with exact full force-balance rows."""
    for _ in range(steps):
        if not state.frontier or monotonic() >= deadline:
            break
        item = heapq.heappop(state.frontier)
        inherited, node, box, cuts, previous_split = item
        try:
            if branch._invalid_order(box, state.order):
                state.nodes[node] = {"node": CertNode(node, "order_infeasible").to_json()}
                continue
            n = state.instance.n
            prior = lower if n >= 7 else None
            radon = n == 7 and state.instance.rho == 3
            support = exclusion_support(state.instance, state.mask, box, state.order,
                                        rank=n >= 7, prior=prior, short_cut=short_cut, radon=radon)
            if support is None:
                record = {"node": CertNode(node, "order_infeasible").to_json(),
                          "geometry_infeasible": True, "rank_geometry": n >= 7,
                          "inductive_support": prior is not None}
                if short_cut is not None:
                    record["certified_r_min"] = str(short_cut)
                if radon:
                    record["radon_geometry"] = True
                state.nodes[node] = record
                continue
            rank_cuts = tuple(record for record in cuts if record["kind"] in ("trace", "frobenius"))
            pair_supports = inherited_pair_rows(cuts, "pair_moment", support)
            hull_supports = inherited_pair_rows(cuts, "morse_lift", support)
            options = {"sdp": True, "order_rlt": True, "rank_cuts": rank_cuts,
                       "force_rows": True, "contract_geometry": True}
            if n >= 7:
                options["rank_geometry"] = True
            if prior is not None:
                options["inductive_support"] = True
                options["integrated_pairs"] = True
            if short_cut is not None:
                options["certified_r_min"] = str(short_cut)
            if radon:
                options["radon_geometry"] = True
            model = force_model(state.instance, state.mask, support, state.order, rank_cuts, prior,
                                integrated_pairs=prior is not None)
            if pair_supports:
                model = with_pair_moment_rows(model, pair_supports)
                options["pair_moment_support"] = pair_supports
            if hull_supports:
                model = with_morse_lift_rows(model, hull_supports)
                options["morse_lift_support"] = hull_supports

            def solve(current):
                limit = max(0.01, min(seconds, deadline - monotonic()))
                if n == 7 and state.instance.rho == 3 and state.mask in (3, 68):
                    result = sdp.solve(current, seconds=limit, ceiling=state.instance.U)
                    if result.primal is not None or branch._leaf(node, result, options, state.instance.U):
                        return result
                return sdp.solve(current, seconds=max(0.01, min(seconds, deadline - monotonic())))

            result = solve(model)
            bound = inherited if result.lower is None else max(inherited, result.lower)
            leaf = branch._leaf(node, result, options, state.instance.U)
            if leaf is None and n == 7 and state.instance.rho == 3 and result.lower is not None:
                gap = state.instance.U - result.lower
                for _ in range(2 if gap <= F(1, 2) else 1):
                    if (result.primal is None or gap > (F(1, 4) if pair_supports else F(5, 4))
                            or monotonic() >= deadline):
                        break
                    supports = propose_pair_moment_rows(model, result.primal)
                    if not supports:
                        break
                    pair_supports = [*pair_supports, *supports]
                    options["pair_moment_support"] = pair_supports
                    if hull_supports:
                        # Replay appends all pair rows before the hull rows.
                        model = force_model(state.instance, state.mask, support, state.order,
                                            rank_cuts, prior, integrated_pairs=prior is not None)
                        model = with_pair_moment_rows(model, pair_supports)
                        model = with_morse_lift_rows(model, hull_supports)
                    else:
                        model = with_pair_moment_rows(model, supports)
                    result = solve(model)
                    if result.lower is not None:
                        bound = max(bound, result.lower)
                        gap = state.instance.U - result.lower
                    leaf = branch._leaf(node, result, options, state.instance.U)
                    if leaf is not None:
                        break
            if leaf is None and n == 7 and state.instance.rho == 3 and result.lower is not None:
                gap = state.instance.U - result.lower
                for _ in range(2 if hull_supports else 4):
                    if result.primal is None or gap > F(2, 5) or monotonic() >= deadline:
                        break
                    supports = propose_morse_lift_rows(model, result.primal)
                    if not supports:
                        break
                    hull_supports = [*hull_supports, *supports]
                    options["morse_lift_support"] = hull_supports
                    model = with_morse_lift_rows(model, supports)
                    result = solve(model)
                    if result.lower is not None:
                        bound = max(bound, result.lower)
                        gap = state.instance.U - result.lower
                    leaf = branch._leaf(node, result, options, state.instance.U)
                    if leaf is not None:
                        break
            if leaf is not None:
                state.nodes[node] = leaf
                continue
            focus = None
            if radon and state.mask == 1:
                # The sole weak pair is the longest one and the first
                # cross edge is maximal in its stabilizer orbit.
                focus = next(((e, q) for e, q in ((0, F(4)), (1, F(5, 4)), (1, F(3, 2)))
                              if support[e][0] < q < support[e][1]), None)
            split = focus or branch.k_choose_split(model, result.primal) or previous_split
            if split is None:
                heapq.heappush(state.frontier, (bound, node, box, cuts, None))
                break
            edge, cut = split
            ids = state.next_id, state.next_id + 1
            children = branch._children(box, edge, cut)
            state.nodes[node] = {"node": CertNode(node, "split", ids, edge, cut).to_json()}
            state.next_id += 2
            child_cuts = rank_cuts
            if pair_supports:
                child_cuts += ({"kind": "pair_moment", "supports": pair_supports[-4 * len(box):]},)
            if hull_supports:
                child_cuts += ({"kind": "morse_lift", "supports": hull_supports[-4 * len(box):]},)
            for child, support in zip(ids, children, strict=True):
                heapq.heappush(state.frontier, (bound, child, support, child_cuts, None))
        except BaseException:
            heapq.heappush(state.frontier, item)
            raise


def exclude(instance, mask, directory, args, lower=None, short_cut=None):
    with (directory / f"{mask}.lock").open("a") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        return _exclude(instance, mask, directory, args, lower, short_cut)


def solve_exclusion_node(instance, mask, order, item, seconds, deadline, lower, short_cut):
    node_id = item[1]
    attempt = SearchState(instance, mask, order, [item], {}, node_id + 1)
    advance_force_exclusion(attempt, 1, seconds, deadline, lower, short_cut)
    return attempt.nodes.get(node_id), attempt.frontier


def advance_parallel_exclusion(state, worker, steps, seconds, deadline, lower, short_cut):
    for offset in range(0, steps, 2):
        if monotonic() >= deadline:
            break
        if len(state.frontier) < 2 or steps - offset == 1:
            advance_force_exclusion(state, steps - offset, seconds, deadline, lower, short_cut)
            break
        left, right = heapq.heappop(state.frontier), heapq.heappop(state.frontier)
        params = state.instance, state.mask, state.order
        try:
            future = worker.submit(solve_exclusion_node, *params, right, seconds, deadline, lower, short_cut)
            local = solve_exclusion_node(*params, left, seconds, deadline, lower, short_cut)
            outcomes = local, future.result()
        except BaseException:
            heapq.heappush(state.frontier, left)
            heapq.heappush(state.frontier, right)
            raise
        for item, (record, frontier) in zip((left, right), outcomes, strict=True):
            if record is None:
                for child in frontier:
                    heapq.heappush(state.frontier, child)
                continue
            node = CertNode.from_json(record["node"])
            if node.kind == "split":
                children = state.next_id, state.next_id + 1
                state.next_id += 2
                remap = dict(zip(node.children, children, strict=True))
                for bound, old_id, box, cuts, split in frontier:
                    heapq.heappush(state.frontier, (bound, remap[old_id], box, cuts, split))
                record = dict(record, node=replace(node, children=children).to_json())
            state.nodes[item[1]] = record


def compact_exclusion_frontier(state, seconds, deadline, lower, short_cut, minimum):
    """Try one exact parent proof for several open sibling boxes."""
    frontier = {item[1]: item for item in state.frontier}
    parents = []

    def walk(node_id, box):
        if node_id in frontier:
            return 1, frontier[node_id][0]
        node = CertNode.from_json(state.nodes[node_id]["node"])
        if node.kind != "split":
            return 0, state.instance.U
        children = branch._children(box, node.split_edge, node.split_value)
        left, right = (walk(i, child) for i, child in zip(node.children, children, strict=True))
        count, bound = left[0] + right[0], min(left[1], right[1])
        if (count >= minimum and max(left[0], right[0]) < minimum
                and (minimum > 2 or bound >= state.instance.U - F(1, 4))):
            parents.append((bound, node_id, box, (), None))
        return count, bound

    walk(0, sdp.initial_box(state.instance, state.mask))
    replacements = {}
    for item in sorted(parents, reverse=True):
        if monotonic() >= deadline:
            break
        record, pending = solve_exclusion_node(state.instance, state.mask, state.order, item,
                                               seconds, deadline, lower, short_cut)
        if not pending:
            replacements[item[1]] = record
    if not replacements:
        return 0

    packed = PackedExclusionNodes({})
    pending = []
    stack = [(0, 0)]
    next_id = 1
    while stack:
        old_id, new_id = stack.pop()
        if old_id in frontier:
            bound, _, box, cuts, split = frontier[old_id]
            pending.append((bound, new_id, box, cuts, split))
            continue
        record = replacements[old_id] if old_id in replacements else state.nodes[old_id]
        node = CertNode.from_json(record["node"])
        children = None
        if node.kind == "split":
            children = next_id, next_id + 1
            next_id += 2
            stack.extend(reversed(tuple(zip(node.children, children, strict=True))))
        certificate = None if node.certificate is None else str(new_id)
        node = replace(node, node_id=new_id, children=children, certificate=certificate)
        packed[new_id] = dict(record, node=node.to_json())
    heapq.heapify(pending)
    state.nodes, state.frontier, state.next_id = packed, pending, next_id
    return len(replacements)


def _exclude(instance, mask, directory, args, lower, short_cut):
    path, force_path, moment_path = exclusion_paths(directory, mask)
    if any(archive.is_file() for archive in (path, force_path, moment_path)):
        return
    if (instance.d, instance.n, instance.rho, mask) == (3, 7, F(6), 0):
        exclude_all_strong_morse7(instance, moment_path)
        return
    checkpoint = directory / f"{mask}.state.gz"
    if checkpoint.is_file():
        with gzip.open(checkpoint, "rt", encoding="utf-8") as source:
            state = SearchState.restore(json.load(source))
    else:
        state = SearchState.start(instance, mask)
    state.nodes = PackedExclusionNodes({key: value if isinstance(value, str)
                                        else json.dumps(value, separators=(",", ":"))
                                        for key, value in state.nodes.items()})
    require(state.instance == instance and state.mask == mask, "different exclusion problem in checkpoint")

    def save():
        data = state.checkpoint()
        data["nodes"] = state.nodes.raw
        data["node_encoding"] = "json"

        def write(output):
            with gzip.GzipFile(fileobj=output, mode="wb", mtime=0, compresslevel=3) as compressed:
                with TextIOWrapper(compressed, encoding="utf-8") as stream:
                    json.dump(data, stream, separators=(",", ":"))

        atomic_archive(checkpoint, write)

    started = monotonic()
    print(f"{directory.parent.name}/{directory.name}: excluding {mask}, "
          f"{len(state.frontier)} pending nodes", flush=True)
    budget = args.nodes
    force_exclusions = getattr(args, "force_exclusions", False) or any(
        cut["kind"] in ("pair_moment", "morse_lift") for _, _, _, cuts, _ in state.frontier for cut in cuts)
    if (force_exclusions and getattr(args, "compact_frontier", True) and instance.rho == 3 and instance.n == 7
            and mask in (3, 68) and len(state.frontier) >= 256):
        before = len(state.frontier)
        since = monotonic()
        sweep_seconds, minimum = (600, 2) if mask == 3 else (1500, 4)
        covered = compact_exclusion_frontier(state, args.seconds_per_node,
                                             min(started + args.graph_seconds, since + sweep_seconds),
                                             lower, short_cut, minimum)
        if covered:
            save()
            print(f"{directory.parent.name}/{directory.name}: graph {mask}, "
                  f"{before - len(state.frontier)} open boxes covered by {covered} parent certificates "
                  f"in {monotonic() - since:.1f}s", flush=True)
    parallel = force_exclusions and getattr(args, "parallel_mask", None) == mask and args.workers < 4
    with ProcessPoolExecutor(max_workers=1) if parallel else nullcontext() as worker:
        while state.frontier and budget > 0:
            seconds_left = started + args.graph_seconds - monotonic()
            if seconds_left <= 0:
                break
            chunk = min(budget, 100)
            if worker is not None:
                advance_parallel_exclusion(state, worker, chunk, args.seconds_per_node,
                                           started + args.graph_seconds, lower, short_cut)
            elif force_exclusions:
                advance_force_exclusion(state, chunk, args.seconds_per_node,
                                        started + args.graph_seconds, lower, short_cut)
            else:
                branch_and_bound(state, max_nodes=chunk, seconds_per_node=args.seconds_per_node,
                                 time_limit=seconds_left)
            budget -= chunk
            if state.frontier:
                save()
                best = min(row[0] for row in state.frontier)
                print(f"{directory.parent.name}/{directory.name}: graph {mask}, "
                      f"{len(state.nodes)} processed nodes, {len(state.frontier)} open, "
                      f"lowest bound {float(best):.9f}", flush=True)
    if state.frontier:
        save()
        raise RuntimeError(f"{directory.name} weak graph {mask} has {len(state.frontier)} open nodes")
    if any(record.get("model", {}).get("force_rows") or record.get("geometry_infeasible")
           for record in state.nodes.values()):
        path = force_path
    atomic_archive(path, lambda out: write_exclusion_tree(state, out))
    print(f"{directory.parent.name}/{directory.name}: excluded {mask}, "
          f"{len(state.nodes)} nodes in {monotonic() - started:.2f}s", flush=True)


class PackedReceipts(Mapping):
    """Decode one exact receipt at a time when streaming a completed tree."""

    def __init__(self, raw):
        self.raw = raw

    def __getitem__(self, key):
        return json.loads(self.raw[key])

    def __iter__(self):
        return iter(self.raw)

    def __contains__(self, key):
        return key in self.raw

    def __len__(self):
        return len(self.raw)


class PackedExclusionNodes(PackedReceipts, MutableMapping):
    def __setitem__(self, key, value):
        self.raw[key] = json.dumps(value, separators=(",", ":"))

    def __delitem__(self, key):
        del self.raw[key]


def continue_localization(root, potential, rigidity, solve, check, checkpoint, max_nodes, split_hint):
    """Build a single WP-1B tree while preserving its unfinished frontier."""
    _, refs, local = localization._root_references(root, rigidity, potential)
    d_max = F(rigidity["D_max"])
    gram_cutoff = localization._gram_cutoff(rigidity)
    context = {"instance": branch._instance_json(root.instance), "mask": root.weak_mask,
               "order": [list(pair) for pair in root.order],
               "support": [[str(lo), str(hi)] for lo, hi in root.box], "rigidity": rigidity}
    next_id = 1
    pending, nodes, receipts = [(0, root.box)], [], {}
    if checkpoint.exists():
        with gzip.open(checkpoint, "rt", encoding="utf-8") as source:
            saved = json.load(source)
        if "support" not in saved["context"]:
            saved["context"]["support"] = context["support"]
        require(saved["context"] == context, "candidate checkpoint has different premises")
        next_id, nodes, receipts = saved["next_id"], saved["nodes"], saved["receipts"]
        if saved.get("receipt_encoding") != "json":
            receipts = {key: json.dumps(value, separators=(",", ":")) for key, value in receipts.items()}
        pending = [(i, tuple((F(lo), F(hi)) for lo, hi in box))
                   for i, box in saved["frontier"]]
        del saved
    leaf_kind = {"excluded_energy": "dual", "excluded_farkas": "farkas",
                 "order_infeasible": "order_infeasible", "excluded_distance": "dual"}
    localized_kinds = {"krawczyk", "rigidity_ball", "gram_ball"}
    found_reference = any(json.loads(value)["closure"] in localized_kinds for value in receipts.values())
    reference_width = Interval.rational(d_max / (4 * len(root.box))).sqrt().bounds()[0]

    def distance_lower(box, reference):
        return sum(max(a - q, q - b, F(0))**2 for (a, b), q in zip(box, reference, strict=True))

    def nearest(box):
        return min(refs, key=lambda ref: (distance_lower(box, ref.distances),
                                         localization._box_distance_upper(box, ref.distances)))

    if not found_reference:
        pending.sort(key=lambda item: distance_lower(item[1], nearest(item[1]).distances), reverse=True)

    def split_near_reference(box):
        if found_reference:
            return localization._split(box)
        reference = nearest(box).distances
        if distance_lower(box, reference) == 0:
            widths = [max(q - lo, hi - q) for (lo, hi), q in zip(box, reference, strict=True)]
            for e in sorted(range(len(box)), key=widths.__getitem__, reverse=True):
                if widths[e] <= reference_width:
                    break
                lo, hi = box[e]
                q = reference[e]
                proposed = q + reference_width if hi - q >= q - lo else q - reference_width
                if lo < proposed < hi:
                    cut = branch._dyadic_between(lo, hi, proposed)
                    if cut is not None:
                        return e, cut
        return localization._split(box)

    def save():
        record = {"context": context, "nodes": nodes, "receipts": receipts, "next_id": next_id,
                  "receipt_encoding": "json",
                  "frontier": [[i, [[str(lo), str(hi)] for lo, hi in box]] for i, box in pending]}

        def write(output):
            with gzip.GzipFile(fileobj=output, mode="wb", mtime=0, compresslevel=3) as compressed:
                with TextIOWrapper(compressed, encoding="utf-8") as stream:
                    json.dump(record, stream, separators=(",", ":"))

        atomic_archive(checkpoint, write)

    while pending:
        node_id, inherited = pending[-1]
        box = localization._clip_order(inherited, root.order)
        analytic = localization._analytic_leaf(root, box, potential, refs, local, d_max)
        receipt = None
        if analytic is not None:
            closure, rep = analytic
            receipt = {"closure": closure, "representative": rep}
        else:
            rep = min(range(len(refs)), key=lambda i: localization._box_distance_upper(box, refs[i].distances))
            kind = "distance"
            objective = localization._objective(root, box, refs, kind, rep, localization_model, sdp)
            proof = solve(kind, objective)
            if proof is not None:
                bound = check(kind, objective, proof)
                closure = localization._objective_leaf(kind, bound, root.instance.U, d_max, gram_cutoff)
                if closure is not None:
                    receipt = {"closure": closure, "representative": rep, "objective": kind,
                               "proof": proof, "lower": None if bound is None else str(bound)}
        if receipt is not None:
            key = str(node_id)
            receipts[key] = json.dumps(receipt, separators=(",", ":"))
            nodes.append(CertNode(node_id, leaf_kind.get(closure, "localized"), certificate=key).to_json())
            found_reference |= closure in localized_kinds
            pending.pop()
        else:
            if next_id + 2 > max_nodes:
                save()
                raise RuntimeError(f"candidate exceeded {max_nodes} nodes with {len(pending)} open")
            split = split_hint() if found_reference and analytic is None else None
            edge, cut = split or split_near_reference(box)
            left, right = localization._child_boxes(box, edge, cut)
            children = (next_id, next_id + 1)
            nodes.append(CertNode(node_id, "split", children, edge, cut).to_json())
            branches = [(children[1], right), (children[0], left)]
            if not found_reference:
                branches.sort(key=lambda item: distance_lower(item[1], nearest(item[1]).distances), reverse=True)
            pending[-1:] = branches
            next_id += 2
        if pending and len(nodes) % 100 == 0:
            save()
            print(f"{checkpoint.parent.parent.name}/{checkpoint.parent.name}: "
                  f"{len(nodes)} candidate nodes processed, {len(pending)} on the frontier", flush=True)
    return {"archive": CertArchiveSpec("localization", 0, len(nodes)).to_json(),
            "nodes": nodes, "receipts": PackedReceipts(receipts), "rigidity": rigidity,
            "reference_orbits_ordered": len(refs),
            "ordered_representatives": [list(ref.action) for ref in refs]}


def localize(instance, potential, directory, case, args):
    started = monotonic()
    rho, n, points, mask = case["rho"], case["n"], case["witness"], case["weak_mask"]
    upper = instance.U
    path = directory / "candidate.json.gz"
    if path.is_file():
        with gzip.open(path, "rt", encoding="utf-8") as stream:
            previous = json.loads(stream.readline())["base_case"]
        require(all(previous[key] == value for key, value in case.items()),
                "archived candidate has different premises")
        return F(previous["L"])
    krawczyk = localization.certify_krawczyk(points, potential, upper)
    _, rigidity = localization.certify_rigidity_ball(krawczyk, potential)
    if n >= 6:
        for _ in range(6):
            try:
                _, larger = localization.certify_rigidity_ball(
                    krawczyk, potential, radius=F(rigidity["R_max"]) * F(5, 4))
            except ValueError:
                break
            rigidity = larger
    from_certificate = critical_energy(krawczyk, potential).bounds()[0]
    proved_lower = round_down(from_certificate)
    root = candidate_root(instance, mask)
    if (rho, n) == (3, 6):
        pairs = census.edges(n)
        matching = tuple(pairs.index(edge) for edge in ((0, 1), (2, 3), (4, 5)))
        priority = (*matching, *(i for i in range(len(pairs)) if i not in matching))
        root = replace(root, order=priority_order(n, mask, priority))
        case["candidate_order"] = [list(pair) for pair in root.order]
    if (rho, n) == (3, 7):
        distances = localization._exact_q(localization._coordinates(points))
        priority = sorted(range(len(distances)), key=distances.__getitem__, reverse=True)
        root = replace(root, order=priority_order(n, mask, priority))
        case["candidate_order"] = [list(pair) for pair in root.order]
    solve_count = 0
    lower = {int(k): F(v) for k, v in case["prior_lower_bounds"].items()}
    previous_bound = lower[n - 1]
    prior = lower if n >= 7 else None
    short_cut = (F(case["support_separation"][1]["r_min"])
                 if "support_separation" in case else None)
    last_proposal = None
    last_bound = None
    last_split_inputs = None

    def propose(kind, objective):
        nonlocal solve_count, last_proposal, last_bound, last_split_inputs
        if kind != "distance":
            return None
        solve_count += 1
        if solve_count % 30 == 0:
            print(f"M{n}({rho}): {solve_count} localization solves "
                  f"in {monotonic() - started:.1f}s", flush=True)
        radon = (rho, n) == (3, 7)
        contracted = (contracted_distance_model(objective, previous_bound, prior,
                                                integrated_pairs=prior is not None, short_cut=short_cut,
                                                radon=radon)
                      if n >= 6 else objective)
        flags = {"sublevel_contraction": True, "inductive_rows": prior is not None,
                 "integrated_pairs": prior is not None}
        if short_cut is not None:
            flags["certified_r_min"] = str(short_cut)
        if radon:
            flags["radon_geometry"] = True
        if contracted is None:
            last_split_inputs = None
            last_proposal, last_bound = dict(flags, receipt=None), None
            return last_proposal
        model, terms, offset = contracted
        result = sdp.solve(model, objective=terms, constant=offset,
                           seconds=args.seconds_per_node)
        if ((rho, n) == (3, 7) and result.lower is not None and result.primal is not None
                and result.lower < -F(rigidity["D_max"])):
            supports = propose_pair_moment_rows(model, result.primal)
            if supports:
                stronger = with_pair_moment_rows(model, supports)
                improved = sdp.solve(stronger, objective=terms, constant=offset,
                                     seconds=args.seconds_per_node)
                if improved.certificate and (improved.certificate["farkas"]
                                              or improved.lower > result.lower):
                    model, result = stronger, improved
                    flags["pair_moment_support"] = supports
            if result.primal is not None and result.lower < -F(rigidity["D_max"]):
                cuts = propose_morse_lift_rows(model, result.primal)
                if cuts:
                    stronger = with_morse_lift_rows(model, cuts)
                    improved = sdp.solve(stronger, objective=terms, constant=offset,
                                         seconds=args.seconds_per_node)
                    if improved.certificate and (improved.certificate["farkas"]
                                                  or improved.lower > result.lower):
                        model, result = stronger, improved
                        flags["morse_lift_support"] = cuts
        if result.certificate is None or contracted is objective:
            last_proposal = result.certificate
        else:
            last_proposal = dict(flags, receipt=result.certificate)
        last_bound = (None if result.certificate is None or result.certificate["farkas"]
                      else result.lower)
        last_split_inputs = (model, result.primal) if radon and result.primal is not None else None
        return last_proposal

    def check(kind, objective, receipt):
        # The solver has already rebuilt the exact rational dual bound.
        # Standalone replay still reconstructs the model from the archive.
        if n >= 7 and receipt is last_proposal:
            return last_bound
        return check_candidate_dual(kind, objective, receipt, previous_bound, lower=lower,
                                    short_cut=short_cut)

    def split_hint():
        return branch.k_choose_split(*last_split_inputs) if last_split_inputs is not None else None

    if n >= 7:
        tree = continue_localization(root, potential, rigidity, propose, check,
                                     directory / "candidate.state.gz", args.nodes, split_hint)
    else:
        tree = localization.localize_candidate_graph(
            root, potential, rigidity, force_rows=sdp, model_for_box=localization_model,
            solve=propose, replay=check, max_nodes=args.nodes,
        )
    tree["base_case"] = dict(case, L=str(proved_lower))
    atomic_archive(path, lambda out: localization.write_localization_tree(tree, out))
    print(f"M{n}({rho}): {len(tree['nodes'])} localization nodes, "
          f"{tree['reference_orbits_ordered']} ordered representatives, "
          f"L={proved_lower}, {monotonic() - started:.2f}s", flush=True)
    return proved_lower


def build_case(rho, n, survey, lower, args):
    directory = case_path(rho, n)
    directory.mkdir(parents=True, exist_ok=True)
    tau = F(1, 5)
    potential = MorseSpec(rho)
    record = survey[rho, n]
    minimum = record["minimum"]
    require(minimum["point_group"] == POINT_GROUPS[n], "unexpected survey minimum")
    upper = round_down(F(minimum["energy_extended_precision"])) + F(1, SCALE)
    if record["runner_up"]:
        require(upper < F(record["runner_up"]["energy_extended_precision"]),
                "witness threshold reaches the surveyed runner-up")
    points, mask = canonical_witness(minimum["coordinates_extended_precision"], potential, tau)
    require(witness_mask(points, potential, tau) == mask, "canonical witness relabeling failed")
    witness = localization.certify_witness(points, potential, upper)
    separate = prove_separation(3, n, potential, upper, lower, tau, force_case_seconds=30)
    require(separate.excludes_short_weak_edges, "short-root separation remains open")
    instance = InstanceSpec(3, n, "morse", F(rho), upper, tau,
                            separate.r_min, separate.diameter, True)
    max_weak = weak_edge_limit(n, upper, tau)
    graphs = census.burnside_census(n, max_weak)
    survivors, deletions = census.filter_by_deletion(n, graphs, tau, upper, lower)
    require(mask in {graph.mask for graph in survivors}, "candidate does not survive census")
    print(f"M{n}({rho}): separation tier {separate.tier}, candidate {mask}, "
          f"{len(graphs)} graphs before deletion, {len(survivors)} after deletion", flush=True)
    case = {
        "rho": rho, "n": n, "tau": str(tau), "U": str(upper), "weak_mask": mask,
        "witness": points, "witness_energy_upper": str(witness.bounds()[1]),
        "separation": separation_json(separate), "census": [list(graph) for graph in graphs],
        "max_weak_edges": max_weak, "deletions": deletion_json(deletions),
        "prior_lower_bounds": {str(k): str(v) for k, v in lower.items()},
    }
    # The candidate tree can independently use a sharper shortest-pair
    # certificate. Keep the graph-exclusion roots stable across resumes.
    candidate_instance = instance
    candidate_path = directory / "candidate.json.gz"
    if not candidate_path.exists() and n >= 6:
        auxiliary_tau = F(4, 5)
        auxiliary = prove_separation(3, n, potential, upper, lower, auxiliary_tau,
                                     try_force_cases=False)
        if auxiliary.r_min > separate.r_min:
            candidate_instance = replace(instance, r_min=auxiliary.r_min)
            case["candidate_separation"] = [str(auxiliary_tau), separation_json(auxiliary)]
    case = json.loads(json.dumps(case))
    short_cut = None
    support_path = directory / "support_separation.json"
    if support_path.is_file():
        case["support_separation"] = json.loads(support_path.read_text(encoding="utf-8"))
        short_cut = F(case["support_separation"][1]["r_min"])
        require(separate.r_min < short_cut < instance.diameter, "invalid stronger separation support")
    masks = [graph.mask for graph in survivors if graph.mask != mask]
    if n >= 7:
        masks.sort(key=lambda graph_mask: (
            -graph_mask.bit_count(), (directory / f"{graph_mask}.state.gz").is_file(), graph_mask))
    if args.workers == 1:
        proposed_lower = localize(candidate_instance, potential, directory, case, args)
        for graph in masks:
            exclude(instance, graph, directory, args, lower, short_cut)
        return proposed_lower
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        candidate = pool.submit(localize, candidate_instance, potential, directory, case, args)
        jobs = [pool.submit(exclude, instance, graph, directory, args, lower, short_cut) for graph in masks]
        for job in as_completed([candidate, *jobs]):
            try:
                job.result()
            except Exception:
                print_exc()
                raise
        return candidate.result()


def replay_prefix(rho, through):
    output = subprocess.check_output([sys.executable, "-B", str(HERE / "verify_morse_base.py"),
                                      "--prefix", str(rho), str(through)], text=True)
    print(output.rsplit("\n", 2)[0], flush=True)
    return {int(n): F(bound) for n, bound in json.loads(output.splitlines()[-1]).items()}


def resume_prefix(rho):
    through = 4
    for n in SIZES:
        directory = case_path(rho, n)
        candidate = directory / "candidate.json.gz"
        if not candidate.is_file():
            break
        with gzip.open(candidate, "rt", encoding="utf-8") as stream:
            case = json.loads(stream.readline())["base_case"]
        deleted = {entry[0] for entry in case["deletions"]}
        excluded = {entry[0] for entry in case["census"]} - deleted - {case["weak_mask"]}
        if any(not any(path.is_file() for path in exclusion_paths(directory, mask))
               for mask in excluded):
            break
        through = n
    return replay_prefix(rho, through) if through >= SIZES[0] else {}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rho", type=int, choices=RHOS)
    parser.add_argument("--through", type=int, choices=SIZES, default=SIZES[-1])
    parser.add_argument("--nodes", type=int, default=10000)
    parser.add_argument("--seconds-per-node", type=float, default=3)
    parser.add_argument("--graph-seconds", type=float, default=900)
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=1)
    parser.add_argument("--force-exclusions", action="store_true")
    args = parser.parse_args()
    require(args.nodes >= 1 and args.seconds_per_node > 0 and args.graph_seconds > 0,
            "search budgets must be positive")
    path = HERE.parent / "recon" / "landscape_survey.json"
    survey = {(row["rho"], row["n"]): row
              for row in json.loads(path.read_text())["morse_3d"]}
    require(not (RESULTS / "sha256_manifest.json").exists(),
            "certificate archive already sealed; run verify_morse_base.py for replay")
    for rho in (args.rho,) if args.rho is not None else RHOS:
        lower = START_BOUNDS | resume_prefix(rho)
        for n in SIZES:
            if n > args.through:
                break
            if n not in lower:
                proposed = build_case(rho, n, survey, lower, args)
                proved = replay_prefix(rho, n)
                require(proposed == proved[n], "stale lower bound after construction")
                lower.update(proved)
    if args.rho is None and args.through == SIZES[-1]:
        subprocess.run([sys.executable, "-B", str(HERE / "verify_morse_base.py"), "--seal"],
                       check=True, env=os.environ | THREADS)


if __name__ == "__main__":
    main()
