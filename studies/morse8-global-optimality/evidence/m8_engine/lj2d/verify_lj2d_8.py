"""Replay exact certificate archives for the planar Lennard-Jones octamer."""

import argparse
from collections import Counter, defaultdict
from collections.abc import Mapping
from concurrent.futures import ProcessPoolExecutor
from contextlib import contextmanager
from dataclasses import replace
from fractions import Fraction as F
from functools import lru_cache, partial
import gzip
from itertools import combinations
import json
from math import comb
from multiprocessing import get_context
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from . import verify_lj2d_4_7 as base
from .verify_lj2d_4_7 import read_json, require, write_json

RESULTS = Path(__file__).resolve().parent / "results_8"
SURVEY = RESULTS.parent.parent / "recon" / "landscape_survey.json"
REPORT = "master_lj2d_8_report.json"
UPPER = F("-14.68399013622")
TAU = base.TAU
SIZES = (5, 6, 7)
COMPACT_COUNTS = (8, 54, 374)


class NoClarabel:
    def find_spec(self, fullname, path=None, target=None):
        if fullname.partition(".")[0] == "clarabel":
            raise ImportError("exact octamer replay does not permit Clarabel")


def induction():
    report = read_json(base.RESULTS / base.REPORT)
    require(report["status"] == "verified" and report["total_failures"] == 0
            and report["clarabel_imported"] is False, "unverified LJ4–LJ7 induction")
    levels = report["levels"]
    require(set(levels) == {"4", "5", "6", "7"}, "incomplete induction ladder")
    lower = base.BASE_LOWER | {int(k): F(v["L_N_proved"]) for k, v in levels.items()}
    return lower, {int(k): F(v["U_N"]) for k, v in levels.items()}


def diameter_floor(n, potential, upper, lower):
    """Return a strict diameter and the energy lower bound beyond it."""
    from ..core.separation import _radial

    def floor(radius, path_length):
        pair = _radial(potential, radius)
        cut = min(lower.get(k, F(0)) + lower.get(n - k, F(0)) + k * (n - k) * pair
                  for k in range(1, n // 2 + 1))
        if path_length == n - 1:
            return cut
        outside = n - path_length - 2
        edge_cap = path_length + 1 + 3 * outside + comb(outside, 2)
        return min(cut, -edge_cap + (comb(n, 2) - edge_cap) * pair)

    # If every cut has a pair shorter than radius, these pairs form a
    # connected graph. A shortest path has no chords, and each off-path
    # vertex can meet at most three consecutive vertices along that path.
    options = []
    for path_length in range(1, n):
        lo, hi = 512, 1024
        if floor(F(hi, 512), path_length) <= upper:
            continue
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if floor(F(mid, 512), path_length) > upper:
                hi = mid
            else:
                lo = mid
        radius = F(hi, 512)
        options.append((path_length * radius, floor(radius, path_length)))
    require(options, "partition energy has no certified diameter at radius 2")
    return min(options)


@contextmanager
def separation_diameter(upper, lower, *, replay):
    from ..core import separation

    previous = separation.exact_diameter, separation._diameter_lower

    def construct(n, potential, target, l1, l2):
        require(n == 8 and target == upper and (l1, l2) == (lower[7], lower[6]),
                "unexpected diameter construction context")
        return diameter_floor(n, potential, upper, lower)[0]

    def verify(n, potential, distance, bounds):
        if n == 8 and bounds == lower:
            diameter, floor = diameter_floor(n, potential, upper, lower)
            if distance >= diameter:
                return floor
        return previous[1](n, potential, distance, bounds)

    if replay:
        separation._diameter_lower = verify
    else:
        separation.exact_diameter = construct
    try:
        yield
    finally:
        separation.exact_diameter, separation._diameter_lower = previous


def graph_inputs():
    from ..core.census import burnside_census

    lower, ceilings = induction()
    graphs = burnside_census(8, (comb(8, 2) + UPPER) // (1 - TAU))
    retained, census = base.census_record(8, UPPER, lower, graphs)
    require((len(graphs), len(retained)) == (6996, 4066), "unexpected octamer census")
    return lower, ceilings, retained, census


def read_setup():
    from ..core.census import canonical
    from ..core.localization import certify_witness
    from ..core.potentials import LJSpec
    from ..core.schema import InstanceSpec
    from ..core.separation import replay_separation

    lower, ceilings, graphs, census = graph_inputs()
    saved = read_json(RESULTS / "setup.json")
    require(F(saved["U_8"]) == UPPER and saved["census"] == census
            and saved["prior_lower_bounds"] == {str(k): str(v) for k, v in lower.items()},
            "setup differs from the exact census or induction")
    points = tuple(tuple(map(F, p)) for p in saved["coordinates"])
    require(len(points) == 8 and all(len(p) == 2 for p in points), "wrong witness dimension")
    potential = LJSpec()
    witness_hi = certify_witness(points, potential, UPPER).bounds()[1]
    require(F(saved["witness_energy_upper"]) == witness_hi, "witness energy interval differs")
    mask = saved["candidate"]
    require(mask == base.witness_mask(points, potential) == canonical(8, mask)[0]
            and any(g.mask == mask for g in graphs), "witness graph differs from the census")
    sep = base.unpack_separation(saved["separation"])
    with separation_diameter(UPPER, lower, replay=True):
        replay_separation(2, 8, potential, UPPER, lower, TAU, sep)

    target = F((sep.short_root_upper * 10000).__floor__() + 1, 10000)
    long_min = max(sep.r_min, target)
    instance = InstanceSpec(2, 8, "lj", None, UPPER, TAU, long_min, sep.diameter, True)
    return instance, sep, lower, ceilings, graphs, mask, points


def virial_separation(r, lower):
    """The dilated deletion floors give a sharper virial closest-pair test."""
    from ..core.separation import proof_energy_virial

    if proof_energy_virial(8, UPPER, lower[7], r):
        return True
    # At a stationary point S=sum(u)=sum(u²)=-E, with S<=28. This
    # yields u<=sqrt(28)<53/10 for every pair. Monotonicity then reduces
    # the shifted deletion and Cauchy inequality to S=-UPPER.
    S, y, C = -UPPER, r**-6, 6 - lower[7]
    cap = F(53, 10)
    require(cap**2 > comb(8, 2), "virial cap must exceed the pair bound")
    return (y >= cap or (2 * (S - cap) >= C and (C + 1) * y >= S
                         and y*y + (S-y)**2 / C > S))


def force_section(potential, lower, a, b, cutoff, depths, records, *, budget):
    from ..core import separation

    require(0 < a < b < 1 and 0 < cutoff == depths[0]
            and all(x < y for x, y in zip(depths, depths[1:])), "invalid force section")
    for case, receipt in zip(separation._force_case_records(8, cutoff, depths), records, strict=True):
        left, right, dl, dr = case
        # A backside point is repulsive, so its depth along the closest-pair
        # axis is at most its distance from the endpoint divided by r.
        empty = (left and a * dl[0] > 1) or (right and a * dr[0] > 1)
        if receipt is None:
            if not empty:
                return False
            continue
        shift, wl, wr, mix = map(F, receipt["rates"])
        require(shift >= 0 and 0 <= mix <= 1, "invalid force coefficients")
        diameter = a * (1 + dl[0] + dr[0]) if right else F(0)
        background = ((1 - mix) * separation._scaled_background(potential, 8, lower, diameter, shift)
                      + mix * (2 + shift)**2 / (4 * (1 + shift)) * lower[7])
        profiles = separation._case_profiles(8, *case, (wl, wr), cutoff)
        for (kind, orientations, count), threshold in zip(profiles, receipt["thresholds"], strict=True):
            threshold = F(threshold)
            if any(separation._profile(potential, 8, a, b, shift, weights, mix, kind,
                                       cutoff, threshold, budget) is None for weights in orientations):
                return False
            background += count * threshold
        if background <= UPPER:
            return False
    return True


def replay_extended_separation(instance, separation, lower):
    from ..core.potentials import LJSpec

    if separation.r_min >= instance.r_min:
        return separation.r_min
    path = RESULTS / "extended_separation.json"
    if not path.is_file():
        return separation.r_min
    saved = read_json(path)
    a = F(saved["virial_base"])
    require(separation.r_min <= a < 1 and virial_separation(a, lower), "invalid improved virial bound")
    potential = LJSpec()
    for section in saved["sections"]:
        b = F(section["hi"])
        cutoff = F(section["cutoff"])
        require(force_section(potential, lower, a, b, cutoff, tuple(map(F, section["depths"])),
                              section["records"], budget=section["budget"]),
                "an extended force section failed exact replay")
        a = b
    return a


def induced(n, mask, sizes):
    from ..core.census import canonical, edges

    index = {pair: e for e, pair in enumerate(edges(n))}
    for size in sizes:
        for vertices in combinations(range(n), size):
            keep = tuple(index[pair] for pair in combinations(vertices, 2))
            code = canonical(size, sum((mask >> e & 1) << i for i, e in enumerate(keep)))[0]
            yield size, code, keep


def fragment_bound(size, code, lower, tables):
    exact = -comb(size, 2) + (1 - TAU) * code.bit_count()
    value = tables.get(size, {}).get(code)
    return None if value is False else max(lower[size], exact, value if value is not None else exact)


def deletion_records(graphs, mask, lower, tables):
    records = {}
    for graph in graphs:
        g = graph.mask
        if g == mask:
            continue
        for size, code, keep in induced(8, g, SIZES):
            child = fragment_bound(size, code, lower, tables)
            if child is None:
                records[str(g)] = [size, code, None]
                break
            floor = child - (comb(8, 2) - len(keep)) + (1 - TAU) * (g.bit_count() - code.bit_count())
            if floor > UPPER:
                records[str(g)] = [size, code, str(floor)]
                break
    return records


def deletion_ceiling(n, mask, child_mask, child_edges):
    return UPPER + comb(n, 2) - child_edges - (
        1 - TAU) * (mask.bit_count() - child_mask.bit_count())


def fragment_support(instance, lower, size, mask, upper):
    from ..core import relaxation_sdp as sdp

    child = replace(instance, n=size, U=upper, is_stationary=False)
    box = base.tighten_support(child, mask, sdp.initial_box(child, mask), lower, planar=True)
    return child, box


def empty_fragment(instance, lower, size, mask, upper):
    try:
        fragment_support(instance, lower, size, mask, upper)
    except base.EmptySupport:
        return True
    return False


def cap_exclusions(graphs, candidate, table, excluded):
    records = {}
    for mask in graphs:
        if mask == candidate or mask in excluded:
            continue
        # Larger fragments have a tighter proved unconditional floor.
        for size, code, keep in induced(8, mask, reversed(SIZES)):
            upper = table.get((size, code))
            if upper is not None and deletion_ceiling(8, mask, code, len(keep)) <= upper:
                records[str(mask)] = [size, code, str(upper)]
                break
    return records


def replay_caps(instance, graphs, candidate, lower, deletion, paths):
    cap_file = "subcluster_caps.json"
    if cap_file not in paths:
        return {}
    saved = read_json(paths[cap_file])
    table = {}
    for size, mask, cap in saved["table"]:
        upper = F(cap)
        require(size in SIZES and (size, mask) not in table, "unexpected subcluster cap")
        require(empty_fragment(instance, lower, size, mask, upper), "subcluster cap failed replay")
        table[size, mask] = upper
    already = {int(Path(name).name.split(".")[0]) for name in paths if name.startswith("exclusion/")}
    records = cap_exclusions((g.mask for g in graphs), candidate, table, already | set(map(int, deletion)))
    require(records == saved["exclusions"], "subcluster cap coverage differs")
    return records


def inherited_graphs(graphs, size):
    return sorted({code for graph in graphs for _, code, _ in induced(8, graph.mask, (size,))})


def table_value(model, certificate, lower):
    from ..core import relaxation_sdp as sdp

    if certificate is None:
        return None
    exact = sdp.certificate_bound(model, certificate)
    if certificate["farkas"]:
        require(exact > 0, "nonpositive subcluster Farkas margin")
        return False
    rounded = base.rounded_lower(exact)
    return rounded if rounded > lower else None


def read_tables(instance, graphs, lower, *, audit=None):
    from ..core import relaxation_sdp as sdp

    tables = {}
    for size in SIZES:
        saved = read_json(RESULTS / f"L{size}.json")
        expected = {}
        child = replace(instance, n=size, is_stationary=False)
        masks = set(inherited_graphs(graphs, size))
        for key, certificate in saved.items():
            mask = int(key)
            require(key == str(mask) and mask in masks, "unrecognized subcluster graph")
            model = sdp.make_model(child, mask, is_stationary=False, sdp=False)
            value = table_value(model, certificate, lower[size])
            require(value is not None, "uninformative subcluster certificate")
            expected[key] = value
            if audit is not None:
                audit(model)
        tables[size] = {int(k): v for k, v in expected.items()}
    return tables


def compact_tables(lower, ceilings, *, proposal=None, audit=None):
    """Construct or replay the complete censuses at the inductive ceilings."""
    from ..core import census, relaxation_sdp as sdp, separation
    from ..core.potentials import LJSpec
    from ..core.schema import InstanceSpec

    potential = LJSpec()
    summary = {}
    for size, count in zip(SIZES, COMPACT_COUNTS, strict=True):
        upper = ceilings[size]
        sources = {k: value for k, value in lower.items() if k < size}
        r_min = separation._strict_root_bound(potential, separation.star_budget(size, upper, sources[size-1]),
                                               10000)
        diameter = separation.exact_diameter(size, potential, upper, sources[size-1], sources[size-2])
        require(0 < r_min < 1 and diameter is not None
                and separation._radial(potential, r_min) > separation.star_budget(size, upper, sources[size-1])
                and separation._diameter_lower(size, potential, diameter, sources) > upper,
                "subcluster box lacks nonstationary distance support")
        child = InstanceSpec(2, size, "lj", None, upper, TAU, r_min, diameter, False)
        graphs = census.burnside_census(size, (comb(size, 2)+upper)//(1-TAU))
        require(len(graphs) == count, "unexpected compact subcluster census")
        path = RESULTS / f"compact_L{size}.json"
        log = []
        archived = read_json(path) if path.is_file() else None
        need_proposals = archived is None and proposal is not None
        require(archived is not None or need_proposals, "missing compact subcluster archive")
        for i, graph in enumerate(graphs):
            model = sdp.make_model(child, graph.mask, is_stationary=False, sdp=False)
            problem = census.SubclusterProblem(model, tuple(sources))
            census._check_subcluster(problem, sources)
            if need_proposals:
                raw = proposal(model)
                certificate = raw.certificate
            else:
                require(archived[i]["mask"] == graph.mask, "subcluster mask order differs")
                certificate = archived[i]["certificate"]
            row = census._table_record(problem, certificate)
            log.append({"mask": graph.mask, "certificate": certificate, "lower": None if row.lower is None
                        else str(base.rounded_lower(row.lower)), "vacuous": row.vacuous})
            if audit is not None:
                audit(model)
        if need_proposals:
            write_json(path, log)
        else:
            require(log == archived, "compact subcluster bounds differ")
        summary[str(size)] = {"graphs": count, "certificates": sum(r["certificate"] is not None for r in log),
                              "is_stationary": False}
    return summary


@lru_cache(maxsize=4)
def planar_chord_sets(n):
    from ..core.census import edges
    from ..core.interval160 import Interval

    # In a convex k-gon some angle is at least pi-2*pi/k, so the
    # opposite chord is at least 2*cos(pi/k) times the minimum distance.
    # A point inside the hull of the other points has two rays at angle
    # at least 120 degrees by choosing a containing triangle. A point
    # on a hull segment gives opposite rays. Both cases give at least
    # sqrt(3) times the minimum distance.
    index = {pair: e for e, pair in enumerate(edges(n))}
    pentagon = (3+Interval.rational(5).sqrt().bounds()[0])/2
    hexagon = 2+Interval.rational(2).sqrt().bounds()[0]
    # For six sites with minimum distance 1, assume diameter < 2*cos(pi/8).
    # A six-vertex hull would have perimeter >= 6, but integration of
    # projected edge lengths gives perimeter <= pi * diameter < 6.
    # A site on a hull edge has opposite rays. At an interior site the
    # five ray lengths are in [1,diameter]. At angle <= pi/8 the radial
    # corners give separation < 1. At angle >= 3*pi/4 the chord squared
    # is >= 2+sqrt(2). Thus pair angles are strictly between the two.
    # A containing triangle has consecutive ray gaps g_i in [pi/2,3*pi/4].
    # An extra ray in gap i must be within 3*pi/4-g_(i+2) of the left
    # anchor, or 3*pi/4-g_(i+1) of the right one, by its opposite ray.
    # For consecutive clusters the span g_i + left_i + right_(i+1)
    # is <= 3*pi/2-g_i <= pi, hence <= 3*pi/4 by the pair angle bound.
    # Summing limits the total cluster span to pi/4. Placing five rays
    # among three clusters requires two internal gaps exceeding pi/8.
    return tuple((factor, tuple(index[pair] for pair in combinations(vertices, 2)))
                 for k, factor in ((4, F(2)), (5, pentagon), (6, hexagon))
                 for vertices in combinations(range(n), k))


def planar_chord_requirements(model):
    for factor, indices in planar_chord_sets(model.instance.n):
        threshold = factor * min(model.box[e][0] for e in indices)
        if all(model.box[e][0] < threshold for e in indices):
            yield threshold, tuple(e for e in indices if model.box[e][1] >= threshold)


def planar_diameter_rows(model):
    from ..core import relaxation_sdp as sdp
    from ..core.schema import ExactRow

    s, w = model.variables["s"], model.variables["W"]
    lift = sdp._lift_indices(len(model.box))
    for threshold, eligible in planar_chord_requirements(model):
        first, second = {}, {}
        rhs_first = rhs_second = F(-1)
        for e in eligible:
            q = model.box[e][0]
            a = 1/(threshold-q)
            first[s[e]] = -a
            rhs_first -= a*q
            second[s[e]] = 2*q*a*a
            second[w[lift[e, e]]] = -a*a
            rhs_second += q*q*a*a
        yield ExactRow(first, rhs_first, "planar_diameter")
        yield ExactRow(second, rhs_second, "planar_diameter_squared")


def lifted_force_rows(model):
    from ..core.census import edges
    from ..core.interval160 import Interval
    from ..core.potentials import LJSpec
    from ..core.relaxation_sdp import _lift_indices
    from ..core.schema import ExactRow

    potential = LJSpec()
    n = model.instance.n
    pair_index = {pair: e for e, pair in enumerate(edges(n))}
    q = [Interval.rational(lo, hi) for lo, hi in model.box]
    approximations = []
    for (lo, hi), r in zip(model.box, q, strict=True):
        center = (lo + hi) / 2
        value = 2 * (center**-7 - center**-4)
        slope = 8 * center**-5 - 14 * center**-8
        intercept = value - slope * center
        second = 112 * r.inverse_power(9) - 40 * r.inverse_power(6)
        taylor = second * Interval.rational(lo-center, hi-center).square() * F(1, 2)
        direct = potential.gamma_interval(r) - (intercept + slope * r)
        remainder = Interval(max(taylor.lo, direct.lo), min(taylor.hi, direct.hi))
        approximations.append((intercept, slope, remainder))

    tau, s, w = (model.variables[key] for key in ("tau", "s", "W"))
    lift = _lift_indices(len(q))

    def edge(i, j):
        return pair_index[min(i, j), max(i, j)]

    # The force at i projected along x_i-x_k vanishes. Its double is
    # 2*tau_ik + sum_j [tau_ij + gamma_ij * (q_ik - q_jk)]. An affine
    # approximation to gamma lifts through W, and the remaining product
    # is enclosed over the whole box to bound each side of the row.
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            e = edge(i, k)
            row = defaultdict(F, {tau[e]: F(2)})
            error = Interval.rational(0)
            for j in range(n):
                if j in (i, k):
                    continue
                f, g = edge(i, j), edge(j, k)
                intercept, slope, remainder = approximations[f]
                row[tau[f]] += 1
                row[s[e]] += intercept
                row[s[g]] -= intercept
                row[w[lift[min(e, f), max(e, f)]]] += slope
                row[w[lift[min(g, f), max(g, f)]]] -= slope
                error += remainder * (q[e] - q[g])
            lo, hi = error.bounds()
            yield ExactRow(dict(row), -lo, "lifted_force_upper")
            yield ExactRow({column: -value for column, value in row.items()}, hi, "lifted_force_lower")


@contextmanager
def graph_support(instance, mask, lower, tables):
    from ..core import branch_and_bound as branch
    from ..core.relaxation_sdp import exact_rank_row
    from ..core.schema import ExactRow

    with base.exclusion_support(instance, mask, lower, planar=True):
        previous = branch.make_model
        rows = []
        for size, code, keep in induced(8, mask, SIZES):
            value = fragment_bound(size, code, lower, tables)
            if value is None:
                rows.append(((), F(-1)))
            elif value > lower[size]:
                rows.append((keep, -value))

        @lru_cache(maxsize=2)
        def base_model(box, stationary, order, sdp, order_rlt):
            model = previous(instance, mask, box, is_stationary=stationary, order=order,
                             sdp=sdp, order_rlt=order_rlt, rank_cuts=())
            eps = model.variables["eps"]
            extra = tuple(ExactRow({eps[e]: -1 for e in keep}, cap, "graph_subcluster_energy")
                          for keep, cap in rows)
            all_rows = (*model.inequalities, *extra, *planar_diameter_rows(model))
            if sdp and stationary:
                all_rows = (*all_rows, *lifted_force_rows(model))
            split = next(i for i, row in enumerate(all_rows) if row.tag == "sublevel_energy")
            return replace(model, inequalities=all_rows), split

        def build(actual, actual_mask, box, *, is_stationary, order, sdp, order_rlt, rank_cuts):
            require((actual, actual_mask) == (instance, mask), "exclusion model graph differs")
            model, split = base_model(box, is_stationary, order, sdp, order_rlt)
            if not rank_cuts:
                return model
            cuts = tuple(exact_rank_row(model, cut) for cut in rank_cuts)
            return replace(model, inequalities=(*model.inequalities[:split], *cuts, *model.inequalities[split:]))

        branch.make_model = build
        try:
            yield
        finally:
            branch.make_model = previous


def replay_exclusion(task):
    from ..core import branch_and_bound as branch
    from ..core.schema import assert_no_clarabel

    path, instance, mask, lower, tables = task
    assert_no_clarabel()
    audit = base.BoxAudit()
    with graph_support(instance, mask, lower, tables):
        builder = branch.make_model

        def audited(*args, **kwargs):
            model = builder(*args, **kwargs)
            audit(model)
            return model

        branch.make_model = audited
        try:
            result = branch.verify_exclusion_tree(path, instance, mask)
        finally:
            branch.make_model = builder
    assert_no_clarabel()
    return result, dict(audit.counts), base.peak_rss_kib()


class ArchiveReceipts(Mapping):
    def __init__(self, spool):
        self.spool = spool
        self.offsets = {}

    def __len__(self):
        return len(self.offsets)

    def __iter__(self):
        return iter(self.offsets)

    def __contains__(self, key):
        return key in self.offsets

    def __getitem__(self, key):
        self.spool.seek(self.offsets[key])
        return json.loads(self.spool.readline(), object_pairs_hook=base.unique_keys)["receipt"]

    def add(self, key, line):
        require(key not in self.offsets, "duplicate localization receipt")
        self.offsets[key] = self.spool.tell()
        self.spool.write(line)


@contextmanager
def read_localization_archive(path):
    from ..core.schema import CertArchiveSpec

    # The tree replay visits both children of each split. Keep the node index
    # in memory and address each receipt by offset in a temporary file.
    with TemporaryDirectory(dir=RESULTS) as temporary:
        with (Path(temporary) / "receipts.jsonl").open("w+b") as spool:
            receipts = ArchiveReceipts(spool)
            nodes = []
            with gzip.open(path, "rb") as source:
                tree = json.loads(source.readline(), object_pairs_hook=base.unique_keys)
                archive = CertArchiveSpec.from_json(tree["archive"])
                require(archive.kind == "localization" and archive.node_count > 0,
                        "invalid localization archive")
                for line in source:
                    require(len(nodes) < archive.node_count, "extra localization archive record")
                    record = json.loads(line, object_pairs_hook=base.unique_keys)
                    node = record["node"]
                    key = node.get("certificate")
                    require((key is not None) == ("receipt" in record),
                            "localization receipt and reference differ")
                    if key is not None:
                        receipts.add(key, line)
                    nodes.append(node)
            require(len(nodes) == archive.node_count, "incomplete localization archive")
            yield {**tree, "nodes": nodes, "receipts": receipts}


def replay_localization(instance, mask, lower, audit):
    from ..core import relaxation_sdp as sdp
    from ..core.localization import verify_localization_tree
    from ..core.potentials import LJSpec

    potential = LJSpec()
    root = base.candidate_root(instance, mask, lower, planar=True)
    with (read_localization_archive(RESULTS / "localization.json.gz") as tree,
          base.candidate_support(root, lower, planar=True) as factory):
        proof = verify_localization_tree(root, potential, tree, force_rows=sdp,
                                         model_for_box=factory, audit_model=audit,
                                         replay=partial(replay_candidate_objective, audit=audit))
    lo, hi = base.stationary_energy(tree["rigidity"], potential)
    require(hi < UPPER and proof.reference_orbits_ordered == 1 and proof.localized_leaves > 0,
            "localization has no unique competitive reference orbit")
    return {
        "localization_leaves": proof.localized_leaves + proof.excluded_leaves,
        "localized_leaves": proof.localized_leaves, "open_leaves": 0,
        "reference_orbits_ordered": proof.reference_orbits_ordered,
        "rigidity_R_max": str(proof.rigidity.radius), "stationary_energy_lower": str(lo),
        "stationary_energy_upper": str(hi), "localized_L_8": str(base.rounded_lower(lo)),
        "reference_point_group": reference_point_group(mask, tree["rigidity"], potential),
    }


def candidate_cut_model(model, cuts):
    from ..core.relaxation_sdp import exact_rank_row

    require(len(cuts) <= 16, "too many candidate rank cuts")
    return replace(model, inequalities=model.inequalities + tuple(exact_rank_row(model, row) for row in cuts))


def candidate_reference_model(model, distances):
    from ..core.potentials import ScalarEnvelope, _inverse_power_bounds
    from ..core.relaxation_sdp import exact_row

    rows = []
    for e, ((lo, hi), q) in enumerate(zip(model.box, distances, strict=True)):
        pivot = min(hi, max(lo, q))
        envelope = _inverse_power_bounds(((6, 1), (3, -2)), lo, hi, pivot)
        rows.append(exact_row(model, e, ScalarEnvelope("energy", "q", "lower", envelope.lower)))
    return replace(model, inequalities=model.inequalities + tuple(rows))


def replay_candidate_objective(kind, objective, certificate, *, audit=None):
    from ..core.localization import replay_sdp_objective

    model, terms, offset = objective
    row_count = len(model.inequalities)
    if "reference_distances" in certificate:
        model = candidate_reference_model(model, tuple(map(F, certificate["reference_distances"])))
    if "rank_cuts" in certificate:
        model = candidate_cut_model(model, certificate["rank_cuts"])
    if audit is not None and len(model.inequalities) > row_count:
        audit(replace(model, inequalities=model.inequalities[row_count:]))
    return replay_sdp_objective(kind, (model, terms, offset), certificate)


def reference_point_group(mask, rigidity, potential):
    from ..core import localization as loc
    from ..core.census import edges

    pairs = edges(8)
    actions = loc._graph_actions(8, mask)
    identity = tuple(range(len(pairs)))
    require(len(actions) == 2 and identity in actions, "reference graph has wrong automorphism group")
    action, = (p for p in actions if p != identity)
    vertices = []
    for i in range(8):
        incident = [set(pairs[action[e]]) for e, pair in enumerate(pairs) if i in pair]
        image, = set.intersection(*incident)
        vertices.append(image)
    require(sum(i == j for i, j in enumerate(vertices)) >= 2, "symmetry has fewer than two fixed sites")
    gauge, target, critical, _ = loc._replay_krawczyk(rigidity["krawczyk"], potential)
    q = loc._q(gauge.points(critical))
    require(loc._contains(target, loc.chart_enclosure(tuple(q[i] for i in action), gauge)),
            "reflection does not transport back to the unique stationary root box")
    return "Cs"


def inventory():
    return {path.relative_to(RESULTS).as_posix(): path
            for path in (*(RESULTS / f"L{k}.json" for k in SIZES),
                         *(RESULTS / f"compact_L{k}.json" for k in SIZES),
                         *sorted((RESULTS / "exclusion").glob("*.json*")),
                         RESULTS / "setup.json", RESULTS / "subcluster_deletions.json",
                         RESULTS / "subcluster_caps.json",
                         RESULTS / "localization.json.gz", RESULTS / "rigidity.json",
                         RESULTS / "extended_separation.json")
            if path.is_file()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--partial", action="store_true", help="replay available certificates")
    args = parser.parse_args()
    require(sys.flags.no_site and sys.flags.dont_write_bytecode, "start replay with python -B -S")
    base.configure_process(1.125)
    require(not any(name == base.CORE or name.startswith(base.CORE + ".") for name in sys.modules),
            "the verifier must start in a fresh Python process")
    sys.meta_path.insert(0, NoClarabel())

    from ..core.localization import verify_rigidity_ball
    from ..core.master_verify import check_row_family_soundness, check_separation_identities
    from ..core.potentials import LJSpec
    from ..core.schema import assert_no_clarabel

    assert_no_clarabel()
    started = monotonic()
    instance, sep, lower, ceilings, graphs, candidate, _ = read_setup()
    r_min = replay_extended_separation(instance, sep, lower)
    potential = LJSpec()
    audit = base.BoxAudit()
    paths = inventory()
    require(all(not p.is_symlink() and p.resolve().is_relative_to(RESULTS) for p in paths.values()),
            "certificate path escapes the proof directory")
    hashes = base.hash_inventory(paths)
    if not args.partial:
        manifest = read_json(RESULTS / base.MANIFEST)
        require(manifest == {"algorithm": "sha256", "archives": hashes}, "manifest differs")

    tables_available = all(f"L{k}.json" in paths for k in SIZES)
    compact_available = all(f"compact_L{k}.json" in paths for k in SIZES)
    compact = compact_tables(lower, ceilings, audit=audit) if compact_available else None
    tables = read_tables(instance, graphs, lower, audit=audit) if tables_available else {}
    deletions = deletion_records(graphs, candidate, lower, tables) if tables_available else {}
    if tables_available:
        require(read_json(RESULTS / "subcluster_deletions.json") == deletions,
                "subcluster deletion records differ")
    caps = replay_caps(instance, graphs, candidate, lower, deletions, paths)
    deletions = deletions | caps
    pending = {g.mask for g in graphs if g.mask != candidate and str(g.mask) not in deletions}
    stages = Counter({"subcluster_deletion": len(deletions), "analytic": 0, "root_lp": 0,
                      "root_sdp": 0, "branch_and_bound": 0})
    tree_counts = Counter()
    tasks = []
    for name, path in paths.items():
        if not name.startswith("exclusion/"):
            continue
        mask, stage, extension, zipped = path.name.split(".")
        mask = int(mask)
        require(stage in ("analytic", "root_lp", "root_sdp", "branch_and_bound")
                and (extension, zipped) == ("json", "gz") and mask in pending,
                "unexpected or repeated exclusion archive")
        pending.remove(mask)
        stages[stage] += 1
        tasks.append((path, instance, mask, lower, tables))

    worker_peak = 0
    if tasks:
        with ProcessPoolExecutor(args.workers, mp_context=get_context("fork")) as executor:
            for number, (result, counts, rss) in enumerate(
                    executor.map(replay_exclusion, tasks, chunksize=4), 1):
                require(result["failures"] == 0, "noncandidate exclusion failed")
                tree_counts.update(result)
                audit.counts.update(counts)
                worker_peak = max(worker_peak, rss)
                if number % 250 == 0:
                    print(f"replayed exclusions {number}/{len(tasks)}", file=sys.stderr, flush=True)

    local = {}
    if "rigidity.json" in paths:
        payload = read_json(paths["rigidity.json"])
        ball = verify_rigidity_ball(payload, potential)
        local["rigidity_R_max"] = str(ball.radius)
        local["rigidity_bits"] = payload["bits"]
        local["rigidity_slices"] = payload["slices"]
        local["krawczyk_contraction_inf"] = payload["krawczyk"]["contraction_inf"]
        local["reference_point_group"] = reference_point_group(candidate, payload, potential)
    if "localization.json.gz" in paths:
        local.update(replay_localization(instance, candidate, lower, audit))
    row_checks = check_row_family_soundness(potential, 2)
    sep_checks = check_separation_identities(potential, 2)
    assert_no_clarabel()
    failures = row_checks["violations"] + sep_checks["violations"] + audit.counts["violations"]
    require(failures == 0, "soundness verification reported failures")
    proved = (r_min >= instance.r_min and not pending and tables_available and compact_available
              and local.get("open_leaves") == 0 and not args.partial)
    if not args.partial:
        require(proved, "full proof requires strict separation, all exclusions and localization")
    else:
        require(base.hash_inventory(paths) == hashes, "a partial snapshot archive changed during replay")
        write_json(RESULTS / "partial_manifest.json", {"algorithm": "sha256", "archives": hashes})

    report = {
        "status": "verified" if proved else "partial", "clarabel_imported": False, "total_failures": failures,
        "U_8": str(UPPER), "L_8_proved": local.get("localized_L_8") if proved else None,
        "witness_energy_upper": read_json(paths["setup.json"])["witness_energy_upper"],
        "r_min": str(r_min), "D_8": str(sep.diameter), "short_root_upper": str(sep.short_root_upper),
        "strict_short_separation": r_min > sep.short_root_upper,
        "graphs_raw": 6996, "graphs_filtered": len(graphs),
        "vertex_deletion_exclusions": 6996-len(graphs), "candidate_weak_mask": candidate,
        "stage_counts": dict(stages), "exclusion_nodes": tree_counts["nodes"],
        "non_candidate_excluded": sum(stages.values()),
        "remaining_long_branch_graphs": len(pending), "uniqueness_proved": proved,
        "sha256_manifest_count": len(hashes),
        "row_family_soundness": row_checks, "separation_identities": sep_checks,
        "compact_subcluster_tables": compact,
        "archive_box_audit": dict(audit.counts), "peak_rss_kib": max(worker_peak, base.peak_rss_kib()),
        "replay_wall_seconds": monotonic() - started, **local,
    }
    filename = REPORT if proved else "partial_replay.json"
    write_json(RESULTS / filename, report)
    print(json.dumps(report, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
