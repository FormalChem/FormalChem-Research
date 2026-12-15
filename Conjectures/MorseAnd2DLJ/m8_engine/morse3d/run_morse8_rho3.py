"""Construct rational certificates for the three-dimensional Morse octamer at rho=3."""

import argparse
from collections import Counter
from collections.abc import Mapping
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from contextlib import ExitStack, contextmanager
from dataclasses import replace
from fractions import Fraction as F
from functools import lru_cache, partial
import gzip
import heapq
from itertools import combinations
import json
from math import comb, lcm
from multiprocessing import get_context
import os
from pathlib import Path
from resource import RLIMIT_AS, getrlimit, setrlimit
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results_m8_rho3"
ARCHIVES = RESULTS / "archives"
CHECKPOINTS = RESULTS / "checkpoints"
THREADS = dict.fromkeys(("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                         "RAYON_NUM_THREADS"), "1")
os.environ.update(THREADS)
if hasattr(os, "sched_getaffinity"):
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:4])

import run_morse_base as base

from Conjectures.MorseAnd2DLJ.m8_engine.core import branch_and_bound as branch
from Conjectures.MorseAnd2DLJ.m8_engine.core import census, localization as loc, relaxation_sdp as sdp
from Conjectures.MorseAnd2DLJ.m8_engine.core.interval160 import Interval
from Conjectures.MorseAnd2DLJ.m8_engine.core.potentials import MorseSpec
from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import BoxModelSpec, CertArchiveSpec, CertNode, InstanceSpec


N, D, RHO = 8, 3, F(3)
UPPER, TAU = F(-2204290079, 100000000), F(3, 10)
LOWER = {4: F(-6), 5: F(-4649750253, 500000000), 6: F(-541769151, 40000000),
         7: F(-4388240251, 250000000)}
SIZES = (5, 6, 7)
POTENTIAL = MorseSpec(RHO)
RADIUS = F(3, 128)
SETUP = ARCHIVES / "setup.json.gz"
TABLES = ARCHIVES / "subclusters.json.gz"
DELETIONS = ARCHIVES / "subcluster_deletions.json.gz"
CAPS = ARCHIVES / "subcluster_caps.json.gz"
SEPARATION = ARCHIVES / "separation.json.gz"
RIGIDITY = ARCHIVES / "rigidity.json.gz"
RIGIDITY_EXTENSION = ARCHIVES / "rigidity_larger.json.gz"
CANDIDATE = ARCHIVES / "localization.json.gz"
PREFIX = ARCHIVES / "localization_prefix.json.gz"
PREFIX_EXTENSION = ARCHIVES / "localization_extension.json.gz"
STAGES = ("root_lp", "root_sdp", "branch_and_bound", "force_branch")
require = base.require
BASE_FORCE_MODEL = base.force_model
BASE_EXCLUSION_SUPPORT = base.exclusion_support
STOP = None


def request_stop(_signal, _frame):
    STOP.value = 1


def stopping():
    return STOP is not None and STOP.value


def atomic_archive(path, writer):
    # Only completed files enter the archive directory, including while a
    # concurrent partial replay is enumerating its immutable inputs.
    with TemporaryDirectory(dir=RESULTS) as stage:
        temp = Path(stage)/path.name
        with temp.open("wb") as stream:
            writer(stream)
        os.replace(temp,path)


def write_json(path, value):
    def write(stream):
        level=1 if path.is_relative_to(CHECKPOINTS) else 9
        with gzip.GzipFile(fileobj=stream, mode="wb", filename="", mtime=0, compresslevel=level) as data:
            data.write(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    atomic_archive(path, write)


def read_json(path):
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        return json.load(stream)


@lru_cache(maxsize=512)
def integer_lift_grid(potential,lo,hi):
    points,curvatures,error=base.morse_lift_grid(potential,lo,hi)
    unit=1<<160
    def scaled(rows):
        def integer(v):
            require(unit%v.denominator==0,"lift grid endpoint is not 160-bit dyadic")
            return v.numerator*(unit//v.denominator)
        return tuple(tuple((integer(a),integer(b)) for a,b in row) for row in rows)
    return scaled(points),scaled(curvatures),error


def lift_chord_numerators(potential,lo,hi,coefficients):
    """Lower bounds on the six-field curve, on a common exact denominator."""
    points,curvatures,error=integer_lift_grid(potential,lo,hi)
    scale=lcm(*(c.denominator for c in coefficients))
    weights=[c.numerator*(scale//c.denominator) for c in coefficients]
    endpoints=[sum(w*v[w<0] for w,v in zip(weights,row,strict=True)) for row in points]
    d=error.denominator
    ns=tuple(min(a,b)*d-error.numerator*max(0,sum(w*v[w>0] for w,v in zip(weights,row,strict=True)))
             for a,b,row in zip(endpoints,endpoints[1:],curvatures))
    return ns,d*scale*(1<<160)


def integer_lift_upper(potential,lo,hi,coefficients):
    values,denom=lift_chord_numerators(potential,lo,hi,tuple(-c for c in coefficients))
    return F(-min(values),denom)


@contextmanager
def cached_morse_values():
    with ExitStack() as stack:
        stack.enter_context(patch.object(MorseSpec,"_u",lru_cache(maxsize=32768)(MorseSpec._u)))
        stack.enter_context(patch.object(base,"morse_lift_upper",integer_lift_upper))
        yield


def instance_from_setup(setup):
    row = read_json(SEPARATION)
    require((row["energy_upper"], row["tau"]) == (setup["U_8"], setup["tau"]),
            "separation threshold differs from census")
    return InstanceSpec(D, N, "morse", RHO, UPPER, TAU, F(row["r_min"]), F(row["diameter"]), True)


def prepare():
    import morse3_separation as sep
    if not SEPARATION.is_file():
        write_json(SEPARATION, sep.prove_separation(TAU, LOWER))
    if SETUP.is_file():
        return read_json(SETUP)
    separation = read_json(SEPARATION)
    require(F(separation["energy_upper"]) == UPPER, "separation threshold differs")
    points, mask = base.canonical_witness(separation["witness"], POTENTIAL, TAU)
    limit = base.weak_edge_limit(N, UPPER, TAU)
    graphs = census.burnside_census(N, limit)
    survivors, deletions = census.filter_by_deletion(N, graphs, TAU, UPPER, LOWER)
    require(mask in {graph.mask for graph in survivors}, "candidate absent from census")
    setup = {"U_8": str(UPPER), "tau": str(TAU), "candidate": mask, "witness": points,
             "weak_edge_limit": limit, "census": [list(g) for g in graphs],
             "base_deletions": base.deletion_json(deletions)}
    write_json(SETUP, setup)
    return setup


def survivor_masks(setup):
    deleted = {entry[0] for entry in setup["base_deletions"]}
    return tuple(mask for mask, _ in setup["census"] if mask not in deleted)


def induced(n, mask, sizes):
    index = {pair: e for e, pair in enumerate(census.edges(n))}
    for size in sizes:
        for vertices in combinations(range(n), size):
            edges = tuple(index[pair] for pair in combinations(vertices, 2))
            child = sum((mask >> e & 1) << i for i, e in enumerate(edges))
            yield size, census.canonical(size, child)[0], edges


def fragment_masks(masks):
    by_size = {size: set() for size in SIZES}
    for mask in masks:
        for size, code, _ in induced(N, mask, SIZES):
            by_size[size].add(code)
    return by_size


def subcluster_model(instance, size, mask, conic):
    # An induced cluster inherits the parent distance support. The model has
    # no energy ceiling and makes no assertion about its isolated forces.
    child = replace(instance, n=size, is_stationary=False)
    model = sdp.make_model(child, mask, is_stationary=False, sdp=conic, order_rlt=conic)
    return replace(model, psd_cones=model.psd_cones[:2]) if conic else model


def subcluster_value(model, certificate, *, replay):
    checker = sdp.replay_certificate if replay else sdp.certificate_bound
    value = checker(model, certificate)
    if certificate["farkas"]:
        require(value > 0, "nonpositive subcluster Farkas margin")
        return None
    return base.round_down(value)


def subcluster_task(instance, seconds, job):
    if stopping():
        raise SystemExit(130)
    from Conjectures.MorseAnd2DLJ.m8_engine.lj2d.run_lj2d_8 import highs

    size, mask = job
    path = CHECKPOINTS / f"fragment_{size}_{mask}.json.gz"
    if path.exists():
        return read_json(path)
    baseline = max(LOWER[size], -comb(size, 2) + (1 - TAU) * mask.bit_count())
    row = {"size": size, "mask": mask, "conic": False, "certificate": None,
           "lower": str(baseline)}
    for conic in (False, True):
        model = subcluster_model(instance, size, mask, conic)
        result = sdp.solve(model, seconds=seconds) if conic else highs(model, seconds)
        if result.certificate is None:
            continue
        value = subcluster_value(model, result.certificate, replay=False)
        if value is None or value > F(row["lower"]):
            row.update(conic=conic, certificate=result.certificate,
                       lower=None if value is None else str(value))
        if value is None:
            break
    write_json(path, row)
    return row


def fragment_deletions(masks, candidate, bounds):
    deletions = {}
    for mask in masks:
        if mask == candidate:
            continue
        best = None
        for size, code, edges in induced(N, mask, SIZES):
            value = bounds[size, code]
            if value is None:
                best = (None, size, code, edges)
                break
            lost = comb(N, 2) - len(edges)
            value -= lost - (1 - TAU) * (mask.bit_count() - code.bit_count())
            if value > UPPER and (best is None or value > best[0]):
                best = (value, size, code, edges)
        if best is not None:
            value, size, code, edges = best
            deletions[str(mask)] = [size, code, list(edges), None if value is None else str(value)]
    return deletions


@lru_cache(maxsize=1)
def table_bounds():
    return {(row["size"], row["mask"]): None if row["lower"] is None else F(row["lower"])
            for row in read_json(TABLES)}


def construct_subclusters(pool, instance, masks, candidate, seconds):
    if not TABLES.exists():
        jobs = sorted((size, code) for size, codes in fragment_masks(masks).items()
                      for code in codes)
        rows = list(pool.map(partial(subcluster_task, instance, seconds), jobs))
        write_json(TABLES, rows)
    else:
        rows = read_json(TABLES)
    bounds = table_bounds()
    deletions = fragment_deletions(masks, candidate, bounds)
    if DELETIONS.exists():
        require(read_json(DELETIONS) == deletions, "subcluster deletion archive differs")
    else:
        write_json(DELETIONS, deletions)
    size_counts = dict(sorted(Counter(row["size"] for row in rows).items()))
    proved = dict(sorted(Counter(row["size"] for row in rows if row["certificate"] is not None).items()))
    print(f"nonstationary table inventory={size_counts} improved={proved} "
          f"deletions={len(deletions)}", flush=True)
    return deletions


def fragment_ceiling(parent_mask, child_mask, edges):
    removed_weak = parent_mask.bit_count() - child_mask.bit_count()
    return UPPER + comb(N, 2) - len(edges) - (1 - TAU) * removed_weak


def capped_fragment_model(instance, size, mask, ceiling):
    # On the parent sublevel, the omitted pair budget forces E(child) <= ceiling.
    child = replace(instance, n=size, U=ceiling, is_stationary=False)
    order = sdp.order_chain(size, mask)
    root = BoxModelSpec(child, mask, sdp.initial_box(child, mask), {}, order=order)
    support = base.sublevel_support(root, LOWER[size - 1])
    if support is not None:
        support = base.contract_rank(size, support, order)
    if support is None or branch._invalid_order(support, order):
        return None
    model = sdp.make_model(child, mask, support, is_stationary=False, order=order, order_rlt=True)
    return base.with_integrated_pair_rows(base.with_subcluster_rows(model, base.START_BOUNDS | LOWER))


def capped_fragment_task(instance, seconds, job):
    if stopping():
        raise SystemExit(130)
    size, mask, ceiling = job
    path = CHECKPOINTS / f"cap_{size}_{mask}_{ceiling.numerator}_{ceiling.denominator}.json.gz"
    if path.exists():
        return read_json(path)
    model = capped_fragment_model(instance, size, mask, ceiling)
    row = {"size": size, "mask": mask, "ceiling": str(ceiling), "certificate": None}
    if model is not None:
        result = sdp.solve(model, seconds=seconds)
        if result.certificate is not None and (result.certificate["farkas"] or result.lower > ceiling):
            row["certificate"] = result.certificate
        else:
            row = None
    write_json(path, row)
    return row


def capped_exclusions(masks, candidate, deletions, proofs):
    ceilings = {}
    for row in proofs:
        key = row["size"], row["mask"]
        ceiling = F(row["ceiling"])
        ceilings[key] = max(ceiling, ceilings.get(key, ceiling))
    records = {}
    for mask in masks:
        if mask == candidate or str(mask) in deletions:
            continue
        for size, code, edges in induced(N, mask, SIZES):
            ceiling = ceilings.get((size, code))
            if ceiling is not None and fragment_ceiling(mask, code, edges) <= ceiling:
                records[str(mask)] = [size, code, list(edges), str(ceiling)]
                break
    return records


def construct_caps(pool, instance, masks, candidate, deletions, seconds, budget):
    if CAPS.exists():
        return read_json(CAPS)["exclusions"]
    bounds = {(row["size"], row["mask"]): None if row["lower"] is None else F(row["lower"])
              for row in read_json(TABLES)}
    targets = Counter()
    for mask in masks:
        if mask == candidate or str(mask) in deletions or any(exclusion_path(mask, s).exists() for s in STAGES):
            continue
        jobs = {(size, code, fragment_ceiling(mask, code, edges))
                for size, code, edges in induced(N, mask, SIZES)}
        targets.update(jobs)
    jobs = sorted(targets, key=lambda job: (job[2] - bounds[job[:2]], -targets[job], job))[:budget]
    outcomes = pool.map(partial(capped_fragment_task, instance, seconds), jobs)
    proofs = [row for row in outcomes if row is not None]
    records = capped_exclusions(masks, candidate, deletions, proofs)
    write_json(CAPS, {"proofs": proofs, "exclusions": records})
    print(f"capped nonstationary fragments jobs={len(jobs)} proofs={len(proofs)} "
          f"graphs_excluded={len(records)}", flush=True)
    return records


def exclusion_path(mask, stage):
    return ARCHIVES / "exclusion" / f"{mask}.{stage}.json.gz"


def padded_result(model, result):
    if result.certificate is None:
        return result
    cert = result.certificate
    missing = len(model.psd_cones) - len(cert["factors"])
    if missing:
        cert = {**cert, "factors": [*cert["factors"], *([[]] * missing)]}
    return replace(result, certificate=cert)


def curved_exclusion_model(*args, fragment_bounds=None, **kwargs):
    model = BASE_FORCE_MODEL(*args, **kwargs)
    pivots = tuple((lo + hi) / 2 for lo, hi in model.box)
    rows = list(sdp.curved_force_rows(model, pivots))
    if fragment_bounds is not None:
        for size, code, edges in induced(N, model.weak_mask, SIZES):
            value = fragment_bounds[size, code]
            if value is not None and value > max(LOWER[size], -len(edges) + (1 - TAU) * code.bit_count()):
                terms = {i: -a for e in edges for i, a in sdp._energy_terms(model.variables, e)}
                rows.append(base.ExactRow(terms, -value, "induced_graph_energy"))
    return replace(model, inequalities=(*model.inequalities, *rows))


def fragment_exclusion_support(instance, mask, box, order, *, rank=False, prior=None,
                               short_cut=None, radon=False, fragment_bounds=None):
    """Contract each edge by the sublevel budget left outside an induced fragment."""
    support = BASE_EXCLUSION_SUPPORT(instance, mask, box, order, rank=rank, prior=prior,
                                     short_cut=short_cut, radon=radon)
    if support is None or short_cut is None:
        return support
    require(fragment_bounds is not None, "strengthened support lacks proved fragment bounds")
    edges = set(range(len(box)))
    fragments = [(tuple(sorted(edges.difference(keep))), fragment_bounds[size, code])
                 for size, code, keep in induced(N, mask, SIZES)]
    if any(value is None for _, value in fragments):
        return None
    for _ in range(4):
        minima = [max(POTENTIAL.energy_range(lo, hi)[0], -TAU if mask >> e & 1 else -1)
                  for e, (lo, hi) in enumerate(support)]
        slack = [instance.U - sum(minima)] * len(box)
        for complement, lower in fragments:
            residual = instance.U - lower - sum(minima[e] for e in complement)
            for e in complement:
                slack[e] = min(slack[e], residual)
        if min(slack) < 0:
            return None
        narrowed = []
        for (lo, hi), minimum, remaining in zip(support, minima, slack, strict=True):
            ceiling = minimum + remaining
            if ceiling < 0:
                level = min(63, (-64 * ceiling).__floor__())
                if level > 0:
                    a, b = base.radial_sublevel(POTENTIAL, F(level, 64))
                    lo, hi = max(lo, a), min(hi, b)
            if lo > hi:
                return None
            narrowed.append((lo, hi))
        updated = base.contract_geometry(N, tuple(narrowed), order)
        if updated is None or updated == support:
            return updated
        support = updated
    return support


def advance_curved_exclusion(state, steps, seconds, deadline, short_cut):
    """Process open boxes using rank and stationary force constraints."""
    support_flags = {"rank_geometry": True, "inductive_support": True, "radon_geometry": True}
    if short_cut is not None:
        support_flags["certified_r_min"] = str(short_cut)
    bounds = table_bounds()
    for _ in range(steps):
        if not state.frontier or monotonic() >= deadline or stopping():
            return
        item = heapq.heappop(state.frontier)
        bound, node, box, rank_cuts, previous_split = item
        try:
            support = fragment_exclusion_support(state.instance, state.mask, box, state.order,
                                                 rank=True, prior=LOWER, short_cut=short_cut,
                                                 radon=True, fragment_bounds=bounds)
            if support is None:
                state.nodes[node] = {"node": CertNode(node, "order_infeasible").to_json(),
                                     "geometry_infeasible": True, **support_flags}
                continue
            options = {"sdp": True, "order_rlt": True, "force_rows": True, "integrated_pairs": True,
                       "contract_geometry": True, "rank_cuts": rank_cuts, **support_flags}
            model = curved_exclusion_model(state.instance, state.mask, support, state.order,
                                           rank_cuts, LOWER, integrated_pairs=True,
                                           fragment_bounds=bounds)
            # Far from the cutoff, the unconstrained optimum supplies a primal for branching.
            ceiling = UPPER if bound >= UPPER - F(1, 2) else None
            result = sdp.solve(model, seconds=max(.01, min(seconds, deadline - monotonic())),
                               ceiling=ceiling)
            leaf = branch._leaf(node, result, options, UPPER)
            if leaf is not None:
                state.nodes[node] = leaf
                continue
            if result.lower is not None:
                bound = max(bound, result.lower)
            split = branch.k_choose_split(model, result.primal) or previous_split
            proposed = ()
            if node % 8 == 0 and monotonic() < deadline:
                proposed = tuple(cut for cut in sdp.spectral_cuts(model, result.primal, limit=2)
                                 if cut not in rank_cuts)
            child_cuts = (*rank_cuts, *proposed)[-12:]
            if split is None:
                heapq.heappush(state.frontier, (bound, node, box, child_cuts, None))
                return
            edge, cut = split
            children = (state.next_id, state.next_id + 1)
            child_boxes = branch._children(box, edge, cut)
            state.nodes[node] = {"node": CertNode(node, "split", children, edge, cut).to_json()}
            state.next_id += 2
            for child, child_box in zip(children, child_boxes, strict=True):
                heapq.heappush(state.frontier, (bound, child, child_box, child_cuts, None))
        except BaseException:
            heapq.heappush(state.frontier, item)
            raise


def advance_root(state, stage, seconds):
    bound, node, box, saved_cuts, split = state.frontier[0]
    require(node == 0 and split is None, "root search requires a pending unsplit root")
    conic = stage == "root_sdp"
    options = {"sdp": conic, "order_rlt": conic, "rank_cuts": saved_cuts}
    model = sdp.make_model(state.instance, state.mask, box, is_stationary=True,
                           order=state.order, **options)
    if conic:
        slim = replace(model, psd_cones=model.psd_cones[:2])
        result = padded_result(model, sdp.solve(slim, seconds=seconds))
        if branch._leaf(node, result, options, UPPER) is None:
            result = sdp.solve(model, seconds=seconds)
    else:
        from Conjectures.MorseAnd2DLJ.m8_engine.lj2d.run_lj2d_8 import highs

        result = highs(model, seconds)
    for _ in range(3 if conic else 0):
        if branch._leaf(node, result, options, UPPER) is not None:
            break
        cuts = tuple(cut for cut in sdp.spectral_cuts(model, result.primal)
                     if cut not in options["rank_cuts"])
        if not cuts:
            break
        options["rank_cuts"] += cuts
        model = sdp.make_model(state.instance, state.mask, box, is_stationary=True,
                               order=state.order, **options)
        result = sdp.solve(model, seconds=seconds)
    leaf = branch._leaf(node, result, options, UPPER)
    if leaf is None:
        if result.lower is not None and not (result.certificate or {}).get("farkas"):
            bound = max(bound, result.lower)
        state.frontier[0] = (bound, node, box, options["rank_cuts"], split)
    else:
        state.frontier.clear()
        state.nodes[node] = leaf


def exclusion_task(instance, stage, seconds, nodes, mask, *, graph_seconds=90, strengthen=False,
                   short_cut=None):
    if stopping():
        return mask, "interrupted", 0
    for prior in STAGES:
        if exclusion_path(mask, prior).is_file():
            return mask, prior, 0
    checkpoint = CHECKPOINTS / f"{mask}.branch.gz"
    if stage in ("branch_and_bound", "force_branch"):
        state = branch.SearchState.load(checkpoint) if checkpoint.exists() else branch.SearchState.start(instance, mask)
        require((state.instance, state.mask) == (instance, mask), "checkpoint instance differs")
        deadline = monotonic() + graph_seconds
        try:
            for start in range(0, nodes, 8):
                if not state.frontier or monotonic() >= deadline or stopping():
                    break
                batch = min(8, nodes - start)
                if stage == "branch_and_bound":
                    branch.branch_and_bound(state, max_nodes=batch, seconds_per_node=seconds,
                                            root_lp=False, time_limit=deadline - monotonic())
                elif strengthen:
                    advance_curved_exclusion(state, batch, seconds, deadline, short_cut)
                else:
                    with patch.object(base, "force_model", curved_exclusion_model):
                        base.advance_force_exclusion(state, batch, seconds, deadline, LOWER)
                state.save(checkpoint)
        finally:
            state.save(checkpoint)
    else:
        stamp = CHECKPOINTS / f"{mask}.{stage}.json.gz"
        if stamp.is_file():
            return mask, "open", 1
        state = branch.SearchState.start(instance, mask)
        advance_root(state, stage, seconds)
        if state.frontier:
            if stage == "root_sdp" and not checkpoint.exists():
                state.save(checkpoint)
            write_json(stamp, {"stage": stage, "mask": mask})
    if state.frontier:
        return mask, "open", len(state.frontier)
    if stage in ("branch_and_bound", "force_branch"):
        used_force = any(row.get("geometry_infeasible") or row.get("model", {}).get("force_rows")
                         for row in state.nodes.values())
        stage = "force_branch" if used_force else "branch_and_bound"
    path = exclusion_path(mask, stage)
    atomic_archive(path, lambda out: branch.write_exclusion_tree(state, out))
    return mask, stage, len(state.nodes)


def candidate_root(instance, mask, points):
    distances = loc._exact_q(loc._coordinates(points))
    priority = sorted(range(len(distances)), key=distances.__getitem__, reverse=True)
    return replace(base.candidate_root(instance, mask),
                   order=base.priority_order(N, mask, priority))


def candidate_model(root, box):
    return base.with_subcluster_rows(base.localization_model(root, box), LOWER)


def distance_support(model, *, radon=False):
    box = base.sublevel_support(model, LOWER[7])
    if box is not None:
        box = base.contract_rank(N, box, model.order)
    if box is not None and radon:
        box = base.contract_radon(N, box, model.order)
    return None if box is None or branch._invalid_order(box, model.order) else box


def distance_reference(model, terms):
    return tuple(F(terms.get(column, 0)) / 2 for column in model.variables["s"])


def refine_distance_model(objective, lower, *, budgeted=False):
    """Use a proved squared-distance bound to contract each edge's support."""
    model, terms, offset = objective
    require(lower < 0, "distance refinement requires a negative lower bound")
    reference = distance_reference(model, terms)
    minimum = [max(a-q, q-b, F(0))**2 for (a,b),q in zip(model.box,reference,strict=True)]
    remainder = -lower-sum(minimum) if budgeted else -lower
    if remainder<0:
        return None
    radii = [Interval.rational(remainder+(cost if budgeted else 0)).sqrt().bounds()[1] for cost in minimum]
    clipped = tuple((max(lo,q-radius),min(hi,q+radius))
                    for (lo,hi),q,radius in zip(model.box,reference,radii,strict=True))
    if any(lo > hi for lo, hi in clipped):
        return None
    support = distance_support(replace(model, box=clipped), radon=True)
    if support is None:
        return None
    reduced = base.with_integrated_pair_rows(candidate_model(model, support))
    refined = sdp.distance_model(reduced, reference)
    require(refined[1:] == (terms, offset), "distance objective changed under refinement")
    return refined


@lru_cache(maxsize=1)
def candidate_reference():
    setup = read_json(SETUP)
    root = candidate_root(instance_from_setup(setup),setup["candidate"],setup["witness"])
    payload = read_json(RIGIDITY)
    _,refs,local = loc._root_references(root,payload,POTENTIAL)
    require(len(refs)==1,"ambiguous ordered shape")
    return root,refs[0],local,F(payload["reference_error_squared"])


@lru_cache(maxsize=1)
def force_equations():
    pairs = census.edges(N)
    rows = []
    for i in range(N):
        for k in range(N):
            if i==k:
                continue
            eik = pairs.index(tuple(sorted((i,k))))
            row = []
            for j in range(N):
                if i==j:
                    continue
                e = pairs.index(tuple(sorted((i,j))))
                coeff = Counter((e,eik))
                if j!=k:
                    coeff[pairs.index(tuple(sorted((j,k))))] -= 1
                row.append((e,tuple((f,c) for f,c in coeff.items() if c)))
            rows.append(row)
    return rows


def force_field(q, jacobian):
    """Twice the projection of each equilibrium equation on each incident edge."""
    zero = Interval.rational(0)
    gamma = [POTENTIAL.gamma_interval(x) for x in q]
    slopes = []
    if jacobian:
        for x in q:
            r=x.sqrt()
            u=POTENTIAL.u_interval(x)
            slopes.append((RHO*(u-2*u.square())/x-(u.square()-u)*r.inverse_power(3))/2)
    out = []
    for row in force_equations():
        total = zero
        deriv = [zero]*EDGE_COUNT
        for e,coeff in row:
            linear = sum((q[f].scale(c) for f,c in coeff),zero)
            if jacobian:
                deriv[e] += slopes[e]*linear
                for f,c in coeff:
                    deriv[f] += gamma[e].scale(c)
            else:
                total += gamma[e]*linear
        out.append(deriv if jacobian else total)
    return out


NEWTON = ARCHIVES/"distance_newton.json.gz"
NEWTON_BITS = 32


def build_force_inverse():
    import numpy as np
    _,ref,_,_ = candidate_reference()
    matrix = force_field([Interval.rational(q) for q in ref.distances],True)
    mid = np.array([[float(v.midpoint().bounds()[0]) for v in row] for row in matrix])
    inverse = np.linalg.pinv(mid)
    row = {"bits":NEWTON_BITS,"P":[[round(float(v)*(1<<NEWTON_BITS)) for v in line] for line in inverse]}
    write_json(NEWTON,row)
    print(f"distance force Jacobian rank={np.linalg.matrix_rank(mid)} of {EDGE_COUNT}",flush=True)


@lru_cache(maxsize=4)
def preconditioned_force_rows(preconditioner):
    # Collect identical occurrences of gamma_e and q_f before interval
    # evaluation. P*F has component sum_e gamma_e * sum_f K_tef*q_f.
    terms = []
    for weights in preconditioner:
        K = [[0]*EDGE_COUNT for _ in range(EDGE_COUNT)]
        for w,row in zip(weights,force_equations(),strict=True):
            for e,linear in row:
                for f,c in linear:
                    K[e][f] += w*c
        terms.append(K)
    return terms


def force_newton_box(box, record):
    # Every physical stationary distance vector is a zero of F. Any
    # rational P gives q in c-PF(c)+(I-P[J(box)])*(q-c).
    require(record["bits"]==NEWTON_BITS and len(record["P"])==EDGE_COUNT and
            all(len(row)==len(force_equations()) and all(type(i) is int for i in row)
                for row in record["P"]), "invalid force preconditioner")
    coefficients = preconditioned_force_rows(tuple(map(tuple,record["P"])))
    scale = 1<<NEWTON_BITS
    unit = 1<<160
    zero = Interval.rational(0)
    def linear(weights, intervals):
        lo = sum(w*(v.lo if w>=0 else v.hi) for w,v in zip(weights,intervals,strict=True))
        hi = sum(w*(v.hi if w>=0 else v.lo) for w,v in zip(weights,intervals,strict=True))
        return Interval(lo//scale,-((-hi)//scale))
    for _ in range(10):
        q = [Interval.rational(lo,hi) for lo,hi in box]
        c = [v.midpoint() for v in q]
        delta = [v-z for v,z in zip(q,c,strict=True)]
        gc = [POTENTIAL.gamma_interval(v) for v in c]
        gammas = []
        slopes = []
        for v,z,off,g in zip(q,c,delta,gc,strict=True):
            u=POTENTIAL.u_interval(v)
            slope=(RHO*(u-2*u.square())/v-(u.square()-u)*v.sqrt().inverse_power(3))/2
            slopes.append(slope)
            gammas.append(g+slope*off)
        new = []
        for i,K in enumerate(coefficients):
            center = c[i]-sum((g*linear(row,c) for row,g in zip(K,gc,strict=True)),zero)
            for j,(row,col) in enumerate(zip(K,zip(*K,strict=True),strict=True)):
                derivative = slopes[j]*linear(row,q)+linear(col,gammas)
                identity = Interval(unit,unit) if i==j else zero
                center += (identity-derivative)*delta[j]
            lo,hi = center.bounds()
            a,b = box[i]
            if max(a,lo)>min(b,hi):
                return None
            new.append((max(a,lo),min(b,hi)))
        new = tuple(new)
        if new == box:
            break
        box = new
    return box


def contracted_chart(objective, lower):
    model,terms,_ = objective
    root,ref,local,error = candidate_reference()
    require((model.instance,model.weak_mask,model.order) == (root.instance,root.weak_mask,root.order)
            and distance_reference(model,terms)==ref.distances and lower<0, "unrelated chart objective")
    gauge,target,_,y = local
    try:
        chart = loc.chart_enclosure(ref.unpermute(model.box),gauge,reference=ref.unpermute(ref.distances),
                                    squared_radius=-lower)
        for _ in range(8):
            if loc._contains(target,chart):
                return "root",-error
            image,_ = loc._newton_image(chart,tuple(c.midpoint() for c in chart),gauge,
                                        POTENTIAL,y,pairwise=True)
            ends = [(max(a.lo,b.lo),min(a.hi,b.hi)) for a,b in zip(chart,image,strict=True)]
            if any(lo>hi for lo,hi in ends):
                return "empty",None
            narrowed = tuple(Interval(lo,hi) for lo,hi in ends)
            if chart == narrowed:
                break
            chart = narrowed
    except ValueError:
        pass
    return "open",None


def candidate_energy_objective(objective):
    from run_morse7_rho3 import frame_rank_model, with_force_residuals
    model, terms, shift = objective
    support = distance_support(model, radon=True)
    if support is None:
        return None
    # Each constraint here holds for the original physical point on E <= U.
    # The reference frame is a fixed rational change of vertex coordinates.
    seed = read_json(SETUP)
    points = tuple(tuple(map(F, p)) for p in seed["witness"])
    strong = base.with_integrated_pair_rows(candidate_model(model, support))
    pivots = tuple((lo+hi)/2 for lo,hi in support)
    strong = replace(strong, inequalities=(*strong.inequalities, *sdp.curved_force_rows(strong, pivots)))
    strong = frame_rank_model(with_force_residuals(strong), points)
    return strong, terms, shift


def gram_refinement(objective, lower):
    # G and the reference H are centered, and the linear coefficient
    # for q_ij in 2<G,H> is -2 H_ij. Thus each reference distance is
    # recovered exactly. ||G-H||_F <= sqrt(-lower) controls every edge.
    model,terms,shift = objective
    require(lower<0,"Gram support refinement requires a negative bound")
    h = [-F(terms.get(col,0))/2 for col in model.variables["s"]]
    diag = [F(0) for _ in range(N)]
    for (i,j),off in zip(census.edges(N),h,strict=True):
        diag[i] -= off
        diag[j] -= off
    ref = [diag[i]+diag[j]-2*off for (i,j),off in zip(census.edges(N),h,strict=True)]
    r = 2*Interval.rational(-lower).sqrt().bounds()[1]
    box = tuple((max(lo,q-r),min(hi,q+r)) for (lo,hi),q in zip(model.box,ref,strict=True))
    if any(lo>hi for lo,hi in box):
        return None
    return candidate_energy_objective((replace(model,box=box),terms,shift))


def frame_distance_refinement(objective, lower):
    narrowed = refine_distance_model(objective,lower,budgeted=True)
    if narrowed is None:
        return None
    rebuilt = candidate_energy_objective(narrowed)
    if rebuilt is None:
        return None
    model,terms,offset = rebuilt
    # A verified lower bound on -||q-q_ref||^2 retains the entire ball.
    # In lifted coordinates the resulting quadratic constraint is affine.
    radius = base.ExactRow({i:-v for i,v in terms.items()},offset-lower,"proved_distance_ball")
    return replace(model,inequalities=(*model.inequalities,radius)),terms,offset


SECANT_BALL=ARCHIVES/"secant_ball.json.gz"


def positive_slice(matrix):
    # Interval Schur complements certify positive definiteness on the 18-dimensional slice.
    work=[list(row) for row in matrix]
    for k in range(len(work)):
        pivot=work[k][k]
        if pivot.lo<=0:
            return False
        for i in range(k+1,len(work)):
            ratio=work[i][k]/pivot
            for j in range(i,len(work)):
                work[j][i]=work[i][j]=work[i][j]-ratio*work[k][j]
    return True


@lru_cache(maxsize=12)
def secant_weights(limit,ordered_box=None):
    _,ref,local,ref_error=candidate_reference()
    gauge,_,critical,_=local
    points=gauge.points(critical)
    gram,basis=loc._slice_geometry(gauge,points)
    lam=loc._lambda_lower(gram,F(read_json(RIGIDITY)["lambda_0"]))
    deviation=Interval.rational(limit).sqrt()+Interval.rational(ref_error).sqrt()
    eps=(deviation/loc.SQRT2).bounds()[1]
    require(0<eps<lam,"secant support outside the Procrustes estimate")
    radius_sq=eps**2/(2*(lam-eps))
    rows=[]
    slices=32
    outer=ref.unpermute(ordered_box) if ordered_box is not None else None
    for e,(i,j) in enumerate(census.edges(N)):
        edge=tuple(a-b for a,b in zip(points[i],points[j],strict=True))
        q=loc._dot(edge,edge)
        slope=(POTENTIAL.radial_hessian_intervals(q)[0]/2).bounds()[0]
        second=F(0)
        left=right=deviation.bounds()[1]
        if outer is not None:
            a,b=q.bounds()
            left=min(left,max(F(0),b-outer[e][0]))
            right=min(right,max(F(0),outer[e][1]-a))
        prev_l=prev_r=0
        curvature=POTENTIAL.radial_hessian_intervals(q)[2].bounds()[0]/4
        for k in range(1,slices+1):
            lwidth=Interval.rational(left*F(k,slices)).hi
            rwidth=Interval.rational(right*F(k,slices)).hi
            bands=(Interval(q.lo-lwidth,q.hi-prev_l),Interval(q.lo+prev_r,q.hi+rwidth))
            require(bands[0].lo>0,"collision in squared-distance Taylor support")
            curvature=min(curvature,*(POTENTIAL.radial_hessian_intervals(band)[2].bounds()[0]/4
                                      for band in bands))
            second+=F(2*(slices-k)+1,2*slices**2)*curvature
            prev_l,prev_r=lwidth,rwidth
        rows.append((i,j,edge,slope,second))
    return gauge,basis,rows,radius_sq,ref_error


@lru_cache(maxsize=64)
def secant_ball_bound(limit,theta):
    """Bound distance on E <= U inside an outer squared-distance ball."""
    require(0<limit<1 and 0<theta<1,"invalid secant parameters")
    gauge,basis,data,radius_sq,ref_error=secant_weights(limit)
    coercivity=F(1,64)
    weights=[]
    for i,j,edge,slope,b in data:
        # Align with the exact stationary shape, and write z=h_i-h_j.
        # dq=2 edge.z+|z|^2. Stationarity cancels the linear part of
        # sum V'(q*) dq, leaving sum V'(q*) |z|^2. Young's inequality
        # bounds b*dq^2 below. |z|^4 <= 2*radius_sq*|z|^2.
        sign=1 if b>=0 else -1
        along=4*b*(1-sign*theta)
        loss=b*(1-sign/theta)*2*radius_sq
        diag=slope+loss-coercivity/N
        weights.append((i,j,edge,Interval.rational(diag),Interval.rational(along)))
    if not positive_slice(loc._integrated_hessian(weights,basis,gauge.d)):
        return None
    # Hence E-E* >= coercivity*||h||^2. The reference energy comes from
    # the separately checked Krawczyk enclosure. Convert the small aligned
    # displacement back to the original rational reference distance metric.
    critical_lower=base.critical_energy(read_json(RIGIDITY)["krawczyk"],POTENTIAL).bounds()[0]
    small=(UPPER-critical_lower)/coercivity
    require(small>=0,"inconsistent critical energy")
    longest=max(loc._dot(edge,edge).sqrt().bounds()[1] for _,_,edge,_,_ in data)
    dq=(2*longest+Interval.rational(2*small).sqrt())*Interval.rational(N*small).sqrt()
    return (dq+Interval.rational(ref_error).sqrt()).square().bounds()[1]


def projected_distance_form(A,B):
    # Gram of the linear maps dG -> A^(1/2) dG B^(1/2).
    # Both factors are centered, so the centering projectors in
    # dG=-J dD J/2 disappear from the trace.
    pairs=census.edges(N)
    return [[(A[i][k]*B[j][l]+A[i][l]*B[j][k]+A[j][k]*B[i][l]+A[j][l]*B[i][k])/4
             for k,l in pairs] for i,j in pairs]


@lru_cache(maxsize=1)
def transverse_gram_forms():
    _,_,local,_=candidate_reference()
    gauge,_,critical,_=local
    x=loc._center(gauge.points(critical))
    xt=loc._transpose(x)
    P=loc._matmul(loc._matmul(x,loc.inverse3(loc._matmul(xt,x))),xt)
    Q=[[F(i==j)-F(1,N)-P[i][j] for j in range(N)] for i in range(N)]
    S=[[loc.ZERO for j in range(N)] for i in range(N)]
    pairs=census.edges(N)
    for (i,j),q in zip(pairs,loc._q(x),strict=True):
        a=POTENTIAL.radial_hessian_intervals(q)[0]/2
        S[i][i]+=a
        S[j][j]+=a
        S[i][j]=S[j][i]=-a
    # S annihilates the centered critical positions and translations.
    # K=sI-S is a positive semidefinite majorant of -S.
    for s in (F(1,1024),F(1,8),F(1,2),F(1),F(2),F(4),F(8),F(16),F(32)):
        if positive_slice([[(s if i==j else 0)-S[i][j] for j in range(N)] for i in range(N)]):
            break
    else:
        raise ValueError("unresolved stress majorant")
    K=[[s*Q[i][j]-S[i][j] for j in range(N)] for i in range(N)]
    return projected_distance_form(P,K),projected_distance_form(P,Q),projected_distance_form(Q,Q)


@lru_cache(maxsize=64)
def transverse_ball_bound(limit,multiplier,ordered_box=None):
    require(0<limit<1 and multiplier>=0,"invalid transverse Gram parameters")
    _,_,data,_,error=secant_weights(limit,ordered_box)
    eps=((Interval.rational(limit).sqrt()+Interval.rational(error).sqrt())/loc.SQRT2).bounds()[1]
    gap=F(read_json(RIGIDITY)["lambda_0"])-eps
    require(gap>0,"singular reference compression")
    stress,cross,normal=transverse_gram_forms()
    # Relative to P=range(G*) and its centered complement Q, the physical
    # rank-three Gram has blocks A,C,T. A >= gap P implies T=C^T A^-1 C.
    # Thus tr(S T) >= -tr(C K C^T)/gap and
    # ||T||_F^2 <= ||C||_F^2 eps^2/(2 gap^2), since 2||C||_F^2 <= eps^2.
    # Add a nonpositive multiple of the latter constraint to the energy floor.
    factor=multiplier*eps**2/(2*gap**2)
    coercivity=F(1,4096)
    matrix=[[(data[i][4]-coercivity if i==j else 0) - stress[i][j]/gap
             +multiplier*normal[i][j]-factor*cross[i][j]
             for j in range(EDGE_COUNT)] for i in range(EDGE_COUNT)]
    if not positive_slice(matrix):
        return None
    energy=base.critical_energy(read_json(RIGIDITY)["krawczyk"],POTENTIAL).bounds()[0]
    return (Interval.rational((UPPER-energy)/coercivity).sqrt()+Interval.rational(error).sqrt()).square().bounds()[1]


RADIAL_BALL=ARCHIVES/"radial_rigidity.json.gz"


@lru_cache(maxsize=16)
def radial_curvatures(radius, movement_sq):
    # V''(r)=2 rho² [2(u-1/4)²-1/8], u=exp(rho(1-r)).
    # The completed square encloses its minimum even across u=1/4.
    require(0<radius<1,"invalid radial rigidity radius")
    _,_,local,_=candidate_reference()
    gauge,_,critical,_=local
    points=gauge.points(critical)
    _,basis=loc._slice_geometry(gauge,points)
    movement=Interval.rational(movement_sq).sqrt()*radius
    pairs=[]
    for i,j in census.edges(N):
        edge=tuple(a-b for a,b in zip(points[i],points[j],strict=True))
        q=loc._dot(edge,edge)
        r=q.sqrt()
        slope=POTENTIAL.radial_hessian_intervals(q)[0]/2
        second=loc.ZERO
        for k in range(1,33):
            delta=(movement*F(k,32)).hi
            band=Interval(r.lo-delta,r.hi+delta)
            require(band.lo>0,"radial rigidity meets a collision")
            u=POTENTIAL._u(band)
            curvature=2*RHO**2*(2*(u-F(1,4)).square()-F(1,8))
            second+=Interval(curvature.lo,curvature.lo)*F(65-2*k,2048)
        pairs.append((i,j,edge,q,slope,(second-slope).bounds()[0]))
    return gauge,basis,pairs


@lru_cache(maxsize=64)
def radial_rigidity(radius,theta,ordered=False):
    """Coercivity about the exact stationary point on the Procrustes slice."""
    require(0<theta<1,"invalid radial Young factor")
    mu=F(1,64)
    def pair_forms(movement_sq):
        gauge,basis,pairs=radial_curvatures(radius,movement_sq)
        forms=[]
        for i,j,edge,q,slope,b in pairs:
            # With pair displacement z, t=|edge+z|-|edge| and h=edge.z/|edge|,
            # 0<=t-h=(|z|²-t²)/(2|edge|)<=|z|²/(2|edge|).
            # Stationarity cancels sum V'(r)*h. Each remaining pair term
            # is >= slope*|z|²+b*t². Young's inequality absorbs (t-h)².
            sign=1 if b>=0 else -1
            along=q.reciprocal()*(b*(1-sign*theta))
            diagonal=slope+q.reciprocal()*(b*(1-sign/theta)*radius**2*movement_sq/4)-mu/N
            forms.append(loc._integrated_hessian([(i,j,edge,diagonal,along)],basis,gauge.d))
        return forms
    pairs=census.edges(N)
    if ordered:
        # For the two atoms with largest displacements, both endpoints of
        # an edge outside that pair have norms a>=b and 3a²+b²<=R²,
        # so (a+b)²<=R². For a crossing edge a>=b and a²+2b²<=R²
        # gives (a+b)²<=3R²/2. Ties are included in every applicable case.
        forms={v:pair_forms(v) for v in (F(1),F(3,2),F(2))}
        choices=pairs
    else:
        forms={F(2):pair_forms(F(2))}
        choices=[None]
    for top in choices:
        matrices=[forms[F(2) if top is None or e==top else F(3,2) if set(e).intersection(top)
                        else F(1)][k] for k,e in enumerate(pairs)]
        size=len(matrices[0])
        if not positive_slice([[sum((m[i][j] for m in matrices),loc.ZERO) for j in range(size)]
                               for i in range(size)]):
            return None
    ref=read_json(RIGIDITY)
    lam=F(ref["lambda_0"])
    err=Interval.rational(F(ref["reference_error_squared"])).sqrt()
    eps=(Interval.rational(radius**4+2*radius**2*lam).sqrt()-radius**2).bounds()[0]
    require(0<eps<lam and eps**2<=2*radius**2*(lam-eps),"invalid radial Procrustes cutoff")
    cutoff=loc.SQRT2*eps-err
    require(cutoff.lo>1,"empty radial distance cutoff")
    limit=F(Interval(cutoff.lo-1,cutoff.lo-1).square().lo,loc.UNIT)
    require((Interval.rational(limit).sqrt()+err).hi<=(loc.SQRT2*eps).lo,"invalid radial distance cutoff")
    small=(UPPER-base.critical_energy(ref["krawczyk"],POTENTIAL).bounds()[0])/mu
    longest=max(q.sqrt().bounds()[1] for _,_,_,q,_,_ in radial_curvatures(radius,F(2))[2])
    dq=(2*longest+Interval.rational(2*small).sqrt())*Interval.rational(N*small).sqrt()
    bound=(dq+err).square().bounds()[1]
    return {"radius":str(radius),"theta":str(theta),"limit":str(limit),"distance_upper":str(bound),
            **({"ordered_pairs":len(pairs)} if ordered else {})}


def radial_gram_cutoff(ball):
    ref=read_json(RIGIDITY)
    radius=F(ball["radius"])
    lam=F(ref["lambda_0"])
    eps=(Interval.rational(radius**4+2*radius**2*lam).sqrt()-radius**2).bounds()[0]
    return loc._gram_cutoff(dict(ref,epsilon_max=str(eps)))


def construct_radial_rigidity(setup):
    base_ball=construct_rigidity(setup)
    if RIGIDITY_EXTENSION.exists():
        base_ball=read_json(RIGIDITY_EXTENSION)
    prior=read_json(RADIAL_BALL) if RADIAL_BALL.exists() else None
    minimum=F(prior["radius"]) if prior else F(base_ball["R_max"])
    for radius in (F(1,8),F(3,32),F(5,64),F(1,16),F(7,128),F(13,256),F(25,512),F(49,1024),F(3,64),F(5,128),F(1,32)):
        if radius<=minimum:
            break
        for theta in (F(1,8),F(1,4),F(1,16),F(3,8)):
            row=radial_rigidity(radius,theta,ordered=True)
            if row and F(row["distance_upper"])<=F(read_json(RIGIDITY)["D_max"]):
                write_json(RADIAL_BALL,row)
                print(f"radial rigidity radius={radius} theta={theta} squared distance cutoff={float(F(row['limit']))}")
                return
    print("no larger radial rigidity certificate")


def evaluate_secant(row):
    limit=F(row["limit"])
    if "radius" in row:
        computed=radial_rigidity(F(row["radius"]),F(row["theta"]),ordered="ordered_pairs" in row)
        require(computed==row,"radial rigidity certificate differs")
        return F(computed["distance_upper"])
    if "transverse_multiplier" in row:
        require(set(row)=={"limit","distance_upper","transverse_multiplier"},"invalid transverse ball")
        return transverse_ball_bound(limit,F(row["transverse_multiplier"]))
    require(set(row)=={"limit","distance_upper","theta"},"invalid secant ball")
    return secant_ball_bound(limit,F(row["theta"]))


def construct_secant_ball():
    best=read_json(SECANT_BALL) if SECANT_BALL.exists() else None
    for limit in (F(1,4),F(1,8),F(3,32),F(1,16),F(3,64),F(1,32),F(1,48),F(1,64),F(1,96),F(1,128)):
        if best and limit<=F(best["limit"]):
            break
        for mu in (F(4),F(16),F(1),F(64),F(1,4)):
            bound=transverse_ball_bound(limit,mu)
            if bound is not None and bound<=F(read_json(RIGIDITY)["D_max"]):
                write_json(SECANT_BALL,{"limit":str(limit),"transverse_multiplier":str(mu),
                                        "distance_upper":str(bound)})
                print(f"transverse Gram distance limit={limit}, returned distance upper={float(bound):.9g}",flush=True)
                return
        for theta in (F(1,4),F(1,8),F(3,8),F(1,16)):
            bound=secant_ball_bound(limit,theta)
            if bound is not None and bound<=F(read_json(RIGIDITY)["D_max"]):
                write_json(SECANT_BALL,{"limit":str(limit),"theta":str(theta),"distance_upper":str(bound)})
                print(f"secant distance limit={limit}, returned distance upper={float(bound):.9g}",flush=True)
                return
        print(f"inconclusive secant distance limit={limit}",flush=True)


@lru_cache(maxsize=2)
def ordered_supports(path, version):
    return tuple(tuple(tuple(map(F,b)) for b in row["box"]) for row in read_json(path))


def restrict_candidate_objective(kind,objective,rounds):
    supports=ordered_supports(ORDERED_BOX,ORDERED_BOX.stat().st_mtime_ns)
    require(type(rounds) is int and 0<rounds<=len(supports),"invalid ordered support round")
    model,terms,offset=objective
    root,ref,_,_=candidate_reference()
    require((model.instance,model.weak_mask,model.order)==(root.instance,root.weak_mask,root.order),
            "different ordered candidate domain")
    box=tuple((max(lo,a),min(hi,b)) for (lo,hi),(a,b) in zip(model.box,supports[rounds-1],strict=True))
    if any(a>b for a,b in box):
        return None
    box=loc._clip_order(box,root.order)
    if box is None:
        return None
    if box==model.box:
        return objective
    rebuilt=candidate_model(root,box)
    if kind=="gram":
        new=sdp.gram_model(rebuilt,ref.points)
    elif kind=="distance":
        new=sdp.distance_model(rebuilt,ref.distances)
    else:
        require(kind=="energy","unknown ordered objective")
        new=sdp.energy_model(rebuilt,ref.distances)
    require(new[1:]==(terms,offset),"ordered support changes the objective")
    return new


def radial_exterior_model(model,reference,ball):
    # The distance objective is -sum_e(q_e-reference_e)^2.
    model,terms,offset=sdp.distance_model(model,reference)
    exterior=base.ExactRow(terms,-F(ball["limit"])-offset,"outside_radial_ball")
    return replace(model,inequalities=(*model.inequalities,exterior))


def replay_candidate_dual(kind, objective, proof, *, audit=None, moment_check=None):
    if "candidate_rank_envelope" in proof:
        model,terms,offset=objective
        root=candidate_reference()[0]
        require(kind=="energy" and set(proof)=={"candidate_rank_envelope"} and offset==0 and
                terms==sdp.energy_objective(model) and model.order==root.order,"unrelated rank objective")
        box,order,fragments=radial_envelope_domain(model.instance,model.weak_mask,model.box,root.weak_mask,candidate=True)
        receipt=proof["candidate_rank_envelope"]
        if box is None:
            require(receipt=={"empty":True},"nonempty ordered envelope")
            return None
        require(set(receipt)=={"dual"},"missing ordered envelope dual")
        return radial_envelope_floor(box,order,fragments,receipt["dual"],(model.instance,root.weak_mask,root.weak_mask))
    if "sublevel_partition" in proof:
        model,terms,offset=objective
        root,ref,_,_=candidate_reference()
        exterior=any("exterior" in row or "radial_membership" in row for row in proof["sublevel_partition"].values())
        expected=sdp.distance_model(model,ref.distances)[1:] if exterior else (sdp.energy_objective(model),F(0))
        require(set(proof)=={"sublevel_partition","seven_floors"} and kind==("distance" if exterior else "energy")
                and (terms,offset)==expected and (model.instance,model.weak_mask,model.order)==
                (root.instance,root.weak_mask,root.order),"unrelated candidate partition")
        require(candidate_sublevel_partition(read_json(SETUP),model.box,proof["seven_floors"],
                                             proof["sublevel_partition"],audit=audit,moment_check=moment_check or sextic_leaf_value),"open candidate sublevel")
        return -evaluate_secant(read_json(RADIAL_BALL)) if exterior else None
    if "radial_exterior" in proof:
        model,terms,offset=objective
        root,ref,_,_=candidate_reference()
        require(kind=="distance" and set(proof)=={"radial_exterior","cuts","seven_floors"} and
                (model.instance,model.weak_mask,model.order)==(root.instance,root.weak_mask,root.order)
                and sdp.distance_model(model,ref.distances)[1:]==(terms,offset),"different radial exterior objective")
        ball=read_json(RADIAL_BALL)
        tight=candidate_bound_model(read_json(SETUP),model.box,with_seven_floors(table_bounds(),proof["seven_floors"]))
        outer=radial_exterior_model(candidate_cut_model(tight,proof["cuts"]),ref.distances,ball)
        if audit is not None:
            audit(outer)
        receipt=proof["radial_exterior"]
        require(set(receipt) in ({"dual"},{"dual","curve_coefficients"}),"unexpected exterior receipt")
        dual=receipt["dual"]
        value=sdp.replay_certificate(outer,dual)
        if "curve_coefficients" in receipt:
            value,_=curve_dual(outer,dual,receipt["curve_coefficients"],replay=True)
        require(value>(0 if dual["farkas"] else UPPER),"unproved exterior exclusion")
        return -evaluate_secant(ball)
    if "fragment_distance" in proof or "fragment_energy" in proof:
        energy="fragment_energy" in proof
        key="fragment_energy" if energy else "fragment_distance"
        require(kind==("energy" if energy else "distance") and
                set(proof)==({key,"seven_floors","cuts"} if energy else {key,"seven_floors"}),
                "invalid fragment localization objective")
        model,terms,offset=objective
        root,ref,_,_=candidate_reference()
        require(model.instance==root.instance and model.weak_mask==root.weak_mask and model.order==root.order
                and (energy or distance_reference(model,terms)==ref.distances),"different fragment localization domain")
        tightened=candidate_bound_model(read_json(SETUP),model.box,
                                        with_seven_floors(table_bounds(),proof["seven_floors"]),allow_empty=True)
        if tightened is None:
            require(proof[key] is None,"unexpected dual for empty fragment domain")
            return None
        if energy:
            tightened=candidate_cut_model(tightened,proof["cuts"])
        if audit is not None:
            audit(tightened)
        if energy and set(proof[key])=={"shell_rank_floor"}:
            return shell_rank_floor(tightened.box,proof[key]["shell_rank_floor"])
        if energy and "curve_coefficients" in proof[key]:
            row = proof[key]
            require(set(row) in ({"proof","curve_coefficients"},{"proof","curve_coefficients","child"},
                                 {"proof","curve_coefficients","child","pooled"})
                    and ("pooled" not in row or row["pooled"] is True)
                    and offset==0 and terms==sdp.energy_objective(tightened), "wrong candidate scalar objective")
            value,_ = curve_dual(tightened,row["proof"],row["curve_coefficients"],replay=True)
            if "child" not in row:
                return value
            slacks = []
            box = curve_support(tightened,row["proof"],row["curve_coefficients"],replay=True,slack_rows=slacks)
            require(box is not None and (box!=tightened.box or row.get("pooled")),"absent candidate scalar constraints")
            child = candidate_bound_model(read_json(SETUP),box,with_seven_floors(table_bounds(),proof["seven_floors"]),
                                          allow_empty=True)
            if child is None:
                require(row["child"] is None,"unexpected candidate child")
                return None
            child = candidate_cut_model(child,proof["cuts"])
            if row.get("pooled"):
                child = with_dual_slack(child,slacks,check=True)
            if audit is not None:
                audit(child)
            leaf=row["child"]
            if isinstance(leaf,dict) and set(leaf)=={"dual","curve_coefficients"}:
                value,_=curve_dual(child,leaf["dual"],leaf["curve_coefficients"],replay=True)
                return value
            return loc.replay_sdp_objective(kind,(child,terms,offset),row["child"])
        return loc.replay_sdp_objective(kind,(tightened,terms,offset),proof[key])
    if "radial_gram" in proof:
        require(kind=="gram" and set(proof)=={"radial_gram","previous"},"unexpected radial Gram receipt")
        root,ref,_,_=candidate_reference()
        model,terms,offset=objective
        require((model.instance,model.weak_mask,model.order)==(root.instance,root.weak_mask,root.order)
                and sdp.gram_model(model,ref.points)[1:]==(terms,offset),"different radial Gram domain")
        lower=replay_candidate_dual(kind,objective,proof["previous"],audit=audit,moment_check=moment_check)
        ball=proof["radial_gram"]
        require("radius" in ball and lower is not None and lower>=-radial_gram_cutoff(ball),
                "Gram bound outside radial rigidity ball")
        return -evaluate_secant(ball)/2
    if "local_transverse" in proof:
        require(kind=="distance" and set(proof)=={"previous","local_transverse"},"invalid local Gram receipt")
        lower=replay_candidate_dual(kind,objective,proof["previous"],audit=audit,moment_check=moment_check)
        model,terms,_=objective
        root,ref,_,_=candidate_reference()
        limit,mu=map(F,proof["local_transverse"])
        require(model.instance==root.instance and model.weak_mask==root.weak_mask and model.order==root.order
                and distance_reference(model,terms)==ref.distances and lower is not None and lower>=-limit,
                "different local Gram distance premise")
        value=transverse_ball_bound(limit,mu,model.box)
        require(value is not None,"inconclusive local Gram certificate")
        return -value
    if "secant" in proof:
        require(kind=="distance" and set(proof)=={"secant","previous"},"invalid secant localization")
        lower=replay_candidate_dual(kind,objective,proof["previous"],audit=audit,moment_check=moment_check)
        ball=proof["secant"]
        limit=F(ball["limit"])
        root,ref,_,_=candidate_reference()
        model,terms,_=objective
        require(model.instance==root.instance and model.weak_mask==root.weak_mask and model.order==root.order
                and distance_reference(model,terms)==ref.distances and lower is not None and lower>=-limit,
                "distance bound outside certified secant ball")
        bound=evaluate_secant(ball)
        require(bound is not None and bound==F(ball["distance_upper"]),"secant ball differs")
        return -bound
    if "ordered_rounds" in proof:
        require(set(proof)=={"ordered_rounds","inner"},"invalid ordered support receipt")
        new=restrict_candidate_objective(kind,objective,proof["ordered_rounds"])
        if new is None:
            require(proof["inner"] is None,"nonempty receipt on an empty ordered box")
            return None
        require("ordered_rounds" not in proof["inner"],"duplicate ordered support wrapper")
        return replay_candidate_dual(kind,new,proof["inner"],audit=audit,moment_check=moment_check)
    if "frame_gram" in proof:
        require(kind == "gram" and set(proof) == {"frame_gram"} and proof["frame_gram"],
                "invalid Gram contraction")
        obj = candidate_energy_objective(objective)
        value = None
        for i,dual in enumerate(proof["frame_gram"]):
            if i:
                require(value is not None and value<0,"Gram update follows a closed leaf")
                obj = gram_refinement(obj,value)
            if obj is None:
                require(dual is None and i==len(proof["frame_gram"])-1, "invalid empty Gram support")
                return None
            if audit is not None:
                audit(obj[0])
            value = loc.replay_sdp_objective(kind,obj,dual)
        return value
    if "frame_distance" in proof:
        require(kind=="distance" and set(proof)=={"frame_distance","previous"} and
                "frame_distance" not in proof["previous"],"invalid frame distance refinement")
        lower=replay_candidate_dual(kind,objective,proof["previous"],audit=audit,moment_check=moment_check)
        require(lower is not None and lower<0,"missing previous distance bound")
        refined=frame_distance_refinement(objective,lower)
        if refined is None:
            require(proof["frame_distance"] is None,"unexpected frame distance dual")
            return None
        if audit is not None:
            audit(refined[0])
        return loc.replay_sdp_objective(kind,refined,proof["frame_distance"])
    if "frame_energy" in proof:
        require(kind == "energy" and set(proof) == {"frame_energy"}, "invalid frame energy proof")
        rebuilt = candidate_energy_objective(objective)
        if rebuilt is None:
            require(proof["frame_energy"] is None, "unexpected receipt on empty support")
            return None
        require(proof["frame_energy"] is not None, "missing frame energy dual")
        if audit is not None:
            audit(rebuilt[0])
        return loc.replay_sdp_objective(kind, rebuilt, proof["frame_energy"])
    if "refinements" in proof:
        require(kind == "distance" and set(proof) <= {"initial", "refinements","budgeted_boxes"}
                and bool(proof["refinements"]), "invalid iterative distance receipt")
        lower = base.check_candidate_dual(kind, objective, proof["initial"], LOWER[7],
                                          replay=True, audit=audit, lower=LOWER)
        for i, receipt in enumerate(proof["refinements"]):
            require(lower is not None and lower < 0, "distance refinement follows a closed box")
            objective = refine_distance_model(objective, lower,budgeted=proof.get("budgeted_boxes") is True)
            if objective is None:
                require(receipt is None and i == len(proof["refinements"]) - 1,
                        "empty distance refinement must end the receipt")
                return None
            require(receipt is not None, "distance refinement lacks an exact dual")
            if "force_newton" in receipt:
                require(receipt=={"force_newton":True} and i==len(proof["refinements"])-1,
                        "invalid distance Newton receipt")
                box = force_newton_box(objective[0].box,read_json(NEWTON))
                return None if box is None else -loc._box_distance_upper(box,distance_reference(*objective[:2]))
            if "chart" in receipt:
                verdict,value = contracted_chart(objective,lower)
                require(receipt == {"chart":verdict} and verdict in ("root","empty")
                        and i==len(proof["refinements"])-1,"invalid contracted chart")
                return value
            if audit is not None:
                audit(objective[0])
            lower = loc.replay_sdp_objective(kind, objective, receipt)
        return lower
    if proof.get("distance_box") is True:
        require(kind == "distance" and set(proof) <= {"distance_box", "radon_geometry"},
                "invalid distance-box receipt")
        model, terms, _ = objective
        box = distance_support(model, radon=proof.get("radon_geometry") is True)
        return None if box is None else -loc._box_distance_upper(box, distance_reference(model, terms))
    return base.check_candidate_dual(kind, objective, proof, LOWER[7],
                                     replay=True, audit=audit, lower=LOWER)


def construct_rigidity(setup):
    if RIGIDITY.exists():
        return read_json(RIGIDITY)
    points = setup["witness"]
    krawczyk = loc.certify_krawczyk(points, POTENTIAL, UPPER)
    _, rigidity = loc.certify_rigidity_ball(krawczyk, POTENTIAL, radius=RADIUS, theta_scale=F(3))
    write_json(RIGIDITY, rigidity)
    print(f"rigidity R_max={rigidity['R_max']} slices={rigidity['slices']} "
          f"Krawczyk contraction={float(F(krawczyk['contraction_inf'])):.6g}", flush=True)
    return rigidity


def localization_rigidity(baseline, strengthen):
    if RIGIDITY_EXTENSION.exists():
        return read_json(RIGIDITY_EXTENSION)
    if not strengthen:
        return baseline
    import numpy as np
    local = baseline["krawczyk"]
    replay = loc._replay_krawczyk(local,POTENTIAL)
    gauge,_,critical,_ = replay
    points = gauge.points(critical)
    _,basis = loc._slice_geometry(gauge,points)
    for radius in (F(1,32),F(15,512),F(7,256),F(13,512)):
        for theta in (F(3),F(2),F(4),F(5),F(3,2)):
            try:
                weights,_ = loc._integrated_weights(points,POTENTIAL,radius,theta)
                preconditioner = loc._propose_p(loc._integrated_hessian(weights,basis,gauge.d))
                projected = loc._matmul(basis,loc._interval_matrix(preconditioner))
                matrix = loc._integrated_hessian(weights,projected,gauge.d)
                comparison = np.array([[float(v.bounds()[0] if i==j else -max(map(abs,v.bounds())))
                                        for j,v in enumerate(row)] for i,row in enumerate(matrix)])
                factors = np.linalg.solve(comparison,np.ones(len(comparison)))
                if not np.all(factors>0):
                    continue
                factors = [F(round(float(v/max(factors))*2**24),2**24) for v in factors]
                trial = dict(baseline, R_max=str(radius),theta_scale=str(theta),
                             P=[[str(v*f) for v,f in zip(row,factors,strict=True)] for row in preconditioner])
                _,rigidity = loc._rigidity(local,POTENTIAL,replay,saved=trial)
                loc.verify_rigidity_ball(rigidity,POTENTIAL)
            except (ValueError,ArithmeticError,np.linalg.LinAlgError):
                continue
            write_json(RIGIDITY_EXTENSION,rigidity)
            print(f"rigidity R_max={radius} theta={theta} with exact scaled Gershgorin proof",flush=True)
            return rigidity
    return baseline


class CandidateReceipts(Mapping):
    def __init__(self, directory, keys, updated):
        self.directory = directory
        self.keys_by_id = keys
        self.updated = updated

    def __iter__(self):
        return iter(self.keys_by_id)

    def __len__(self):
        return len(self.keys_by_id)

    def __getitem__(self, key):
        if key not in self.keys_by_id:
            raise KeyError(key)
        if key in self.updated:
            return self.updated[key]
        return read_json(self.directory / f"{key}.json.gz")["receipt"]


def candidate_tree(root, rigidity, baseline, model_for_box, propose, checked, split_hint, max_nodes,
                   objectives):
    """Use the core localization kernels with an atomic journal for every node."""
    _, refs, replay = loc._root_references(root, rigidity, POTENTIAL)
    require(len(refs) == 1, "candidate has multiple ordered representatives")
    reference = refs[0].distances
    d_max, gram_max = F(rigidity["D_max"]), loc._gram_cutoff(rigidity)
    width = Interval.rational(d_max / (2 * len(root.box))).sqrt().bounds()[0]
    directory = CHECKPOINTS / "localization"
    directory.mkdir(exist_ok=True)
    premises = {"instance": branch._instance_json(root.instance), "mask": root.weak_mask,
                "order": [list(pair) for pair in root.order], "rigidity": baseline}
    context = directory / "premises.json.gz"
    if context.exists():
        require(read_json(context) == premises, "candidate checkpoint premises differ")
    else:
        write_json(context, premises)

    def distance_lower(box):
        return sum(max(lo - q, q - hi, F(0))**2
                   for (lo, hi), q in zip(box, reference, strict=True))

    def reference_split(box):
        for e in sorted(range(len(box)), key=lambda i: max(reference[i] - box[i][0],
                                                            box[i][1] - reference[i]), reverse=True):
            lo, hi = box[e]
            q = reference[e]
            cut = q + width if hi - q >= q - lo else q - width
            if lo < cut < hi:
                dyadic = branch._dyadic_between(lo, hi, cut)
                if dyadic is not None:
                    return e, dyadic
        return None

    leaf_types = {"excluded_energy": "dual", "excluded_farkas": "farkas",
                  "order_infeasible": "order_infeasible", "excluded_distance": "dual"}
    pending, nodes, receipt_keys = [(0, root.box)], [], set()
    updated_receipts = {}
    _,next_id = candidate_frontier(root)
    visited = set()
    closures = Counter()
    while pending:
        if stopping():
            raise SystemExit(130)
        node_id, inherited = pending.pop()
        require(node_id not in visited,"repeated candidate node")
        visited.add(node_id)
        box = loc._clip_order(inherited, root.order)
        path = directory / f"{node_id}.json.gz"
        if path.exists():
            record = read_json(path)
            node = CertNode.from_json(record["node"])
            require(node.node_id == node_id, "candidate checkpoint node differs")
            receipt = record.get("receipt")
            if (rigidity != baseline and receipt is not None and "objective" not in receipt
                    and box is not None and receipt["closure"] in ("krawczyk", "excluded_distance")
                    and loc._box_distance_upper(box, reference) <= d_max):
                analytic = loc._analytic_leaf(root, box, POTENTIAL, refs, replay, d_max)
                if analytic != (receipt["closure"], receipt["representative"]):
                    closure, representative = analytic
                    updated_receipts[node.certificate] = {"closure": closure, "representative": representative}
                    node = replace(node, kind=leaf_types.get(closure, "localized"))
                    record = {"node": node.to_json(), "receipt": updated_receipts[node.certificate]}
        else:
            record = {}
            analytic = loc._analytic_leaf(root, box, POTENTIAL, refs, replay, d_max)
            preferred = None
            if analytic is not None:
                record["receipt"] = {"closure": analytic[0], "representative": analytic[1]}
            elif not closures["rigidity_ball"] and not closures["krawczyk"] and distance_lower(box) == 0:
                preferred = reference_split(box)
            if not record and preferred is None:
                for kind in objectives:
                    objective = loc._objective(root, box, refs, kind, 0, model_for_box, sdp)
                    proof = propose(kind, objective)
                    if proof is None:
                        continue
                    exact = checked(kind, objective, proof)
                    closure = loc._objective_leaf(kind, exact, UPPER, d_max, gram_max)
                    if closure is not None:
                        record["receipt"] = {"closure": closure, "representative": 0, "objective": kind,
                                             "proof": proof, "lower": None if exact is None else str(exact)}
                        break
            if "receipt" in record:
                closure = record["receipt"]["closure"]
                node = CertNode(node_id, leaf_types.get(closure, "localized"), certificate=str(node_id))
            else:
                require(next_id + 2 <= max_nodes, f"candidate exceeded {max_nodes} nodes; journal saved")
                edge, cut = preferred or split_hint() or loc._split(box)
                node = CertNode(node_id, "split", (next_id, next_id + 1), edge, cut)
                next_id += 2
            record["node"] = node.to_json()
            write_json(path, record)
        nodes.append(record["node"])
        if node.kind == "split":
            require(node.children[1]>node.children[0]>node_id, "candidate checkpoint split differs")
            child = loc._child_boxes(box, node.split_edge, node.split_value)
            pending.extend(sorted(zip(node.children, child, strict=True),
                                  key=lambda item: distance_lower(item[1]), reverse=True))
        else:
            receipt_keys.add(node.certificate)
            closures[record["receipt"]["closure"]] += 1
        if len(nodes) % 10 == 0:
            print(f"candidate nodes={len(nodes)} open={len(pending)} leaves={dict(closures)}", flush=True)
    return {"archive": CertArchiveSpec("localization", 0, len(nodes)).to_json(),
            "nodes": nodes, "receipts": CandidateReceipts(directory, receipt_keys, updated_receipts),
            "rigidity": rigidity,
            "reference_orbits_ordered": 1, "ordered_representatives": [list(refs[0].action)]}


def localize(setup, seconds, max_nodes, strengthen=False, *, job=None):
    if CANDIDATE.is_file():
        return
    baseline = construct_rigidity(setup)
    rigidity = localization_rigidity(baseline, strengthen)
    require(rigidity["krawczyk"] == baseline["krawczyk"], "rigidity extension changes stationary reference")
    root = candidate_root(instance_from_setup(setup), setup["candidate"], setup["witness"])
    count = 0
    started = monotonic()
    last_result = None
    split_inputs = None

    @lru_cache(maxsize=1)
    def cached_model(box):
        return candidate_model(root, box)

    def model_for_box(_, box):
        return cached_model(box)

    def propose_on_box(kind, objective):
        nonlocal count, last_result, split_inputs
        flags = {"sublevel_contraction": True, "inductive_rows": True, "integrated_pairs": True}
        model, terms, offset = objective
        if kind == "gram" and strengthen:
            obj = candidate_energy_objective(objective)
            receipts = []
            for _ in range(4):
                if obj is None:
                    receipts.append(None)
                    bound = None
                    break
                result = sdp.solve(obj[0],objective=terms,constant=offset,seconds=seconds)
                if result.certificate is None:
                    return None
                receipts.append(result.certificate)
                bound = None if result.certificate["farkas"] else result.lower
                if bound is None or bound >= -loc._gram_cutoff(rigidity) or bound < -F(1,8):
                    break
                nxt = gram_refinement(obj,bound)
                if nxt is not None and nxt[0].box == obj[0].box:
                    break
                obj = nxt
            proof = {"frame_gram":receipts}
            if bound is not None and bound < -loc._gram_cutoff(rigidity) and RADIAL_BALL.exists():
                radial=read_json(RADIAL_BALL)
                if bound>=-radial_gram_cutoff(radial):
                    proof={"previous":proof,"radial_gram":radial}
                    bound=-evaluate_secant(radial)/2
            last_result = proof,bound
            return proof
        if kind == "energy" and strengthen:
            rebuilt = candidate_energy_objective(objective)
            if rebuilt is None:
                proof = {"frame_energy": None}
                last_result = proof, None
                return proof
            tight, _, _ = rebuilt
            result = sdp.solve(tight, objective=terms, constant=offset, seconds=seconds, ceiling=UPPER)
            if result.certificate is not None:
                bound = None if result.certificate["farkas"] else result.lower
                if bound is None or bound > UPPER:
                    proof = {"frame_energy": result.certificate}
                    last_result = proof, bound
                    return proof
            if (ARCHIVES/"seven_moment_fragments.json.gz").is_file() and result.primal is not None:
                floors=selected_seven_floors(model.weak_mask)
                lifted=candidate_bound_model(setup,model.box,with_seven_floors(table_bounds(),floors),allow_empty=True)
                cuts={"rank":[],"pair":[],"lift":[]}
                if lifted is None:
                    proof={"fragment_energy":None,"seven_floors":floors,"cuts":cuts}
                    last_result=proof,None
                    return proof
                cuts={"rank":list(sdp.spectral_cuts(lifted,result.primal,limit=4)),
                      "pair":base.propose_pair_moment_rows(lifted,result.primal),
                      "lift":base.propose_morse_lift_rows(lifted,result.primal)}
                lifted=candidate_cut_model(lifted,cuts)
                improved=sdp.solve(lifted,objective=terms,constant=offset,seconds=seconds,ceiling=UPPER)
                if improved.certificate and (improved.certificate["farkas"] or improved.lower>UPPER):
                    proof={"fragment_energy":improved.certificate,"seven_floors":floors,"cuts":cuts}
                    last_result=proof,None if improved.certificate["farkas"] else improved.lower
                    return proof
                if improved.certificate:
                    value,cs=curve_dual(lifted,improved.certificate)
                    row={"proof":improved.certificate,"curve_coefficients":cs}
                    if value<=UPPER:
                        slacks=[]
                        box=curve_support(lifted,improved.certificate,cs,slack_rows=slacks)
                        if box is not None:
                            row["pooled"]=True
                            child=candidate_bound_model(setup,box,with_seven_floors(table_bounds(),floors),allow_empty=True)
                            if child is None:
                                value,row["child"]=None,None
                            else:
                                child=with_dual_slack(candidate_cut_model(child,cuts),slacks)
                                trial=sdp.solve(child,objective=terms,constant=offset,seconds=seconds,ceiling=UPPER)
                                if trial.certificate:
                                    value=None if trial.certificate["farkas"] else trial.lower
                                    row["child"]=trial.certificate
                    if value is None or value>UPPER:
                        proof={"fragment_energy":row,"seven_floors":floors,"cuts":cuts}
                        last_result=proof,value
                        return proof
        if kind == "distance":
            split_inputs = None
            support = distance_support(model, radon=strengthen)
            reference = distance_reference(model, terms)
            bound = None if support is None else -loc._box_distance_upper(support, reference)
            if bound is None or -bound <= F(rigidity["D_max"]):
                proof = {"distance_box": True}
                if strengthen:
                    proof["radon_geometry"] = True
                last_result = proof, bound
                return proof
            strengthened = base.with_integrated_pair_rows(candidate_model(root, support))
            model, coefficients, constant = sdp.distance_model(strengthened, reference)
            require((coefficients, constant) == (terms, offset), "distance objective changed")
            if strengthen:
                flags["radon_geometry"] = True
        result = sdp.solve(model, objective=terms, constant=offset, seconds=seconds)
        initial_box = model.box
        distance_cutoff = F(rigidity["D_max"])
        if (kind == "distance" and strengthen and result.primal is not None
                and result.lower is not None and -2 * distance_cutoff <= result.lower < -distance_cutoff):
            supports = base.propose_pair_moment_rows(model, result.primal)
            cuts = base.propose_morse_lift_rows(model, result.primal)
            lifted = base.with_morse_lift_rows(base.with_pair_moment_rows(model, supports), cuts)
            if supports or cuts:
                improved = sdp.solve(lifted, objective=terms, constant=offset, seconds=seconds)
                if improved.certificate and (improved.certificate["farkas"] or improved.lower > result.lower):
                    model, result = lifted, improved
                    flags.update(pair_moment_support=supports, morse_lift_support=cuts)
        if result.primal is not None and (kind == "distance" or split_inputs is None):
            split_inputs = model, result.primal
        count += 1
        if count <= 3 or count % 30 == 0:
            value = float(result.lower) if result.lower is not None else None
            print(f"candidate {kind} solves={count} status={result.status} lower={value} "
                  f"wall={monotonic() - started:.1f}s", flush=True)
        if result.certificate is None:
            return None
        proof = {**flags, "receipt": result.certificate} if kind == "distance" else result.certificate
        last_result = (proof, None if result.certificate["farkas"] else result.lower)
        if kind == "distance" and strengthen and not result.certificate["farkas"]:
            refinements = []
            remaining = objective
            lower = result.lower
            previous_box = initial_box
            for _ in range(6):
                if not -F(1, 2) <= lower < -distance_cutoff or stopping():
                    break
                remaining = refine_distance_model(remaining, lower,budgeted=True)
                if remaining is None:
                    refinements.append(None)
                    lower = None
                    break
                tightened = remaining[0]
                if NEWTON.exists() and lower > -F(1,8):
                    new_box = force_newton_box(tightened.box,read_json(NEWTON))
                    rebound = None if new_box is None else -loc._box_distance_upper(new_box,reference)
                    if rebound is None or rebound >= -distance_cutoff:
                        refinements.append({"force_newton":True})
                        lower = rebound
                        break
                if lower > -F(3,20):
                    verdict,chart_bound = contracted_chart(remaining,lower)
                    if verdict != "open":
                        refinements.append({"chart":verdict})
                        lower = chart_bound
                        break
                if tightened.box == previous_box:
                    break
                improved = sdp.solve(tightened, objective=terms, constant=offset, seconds=seconds)
                if improved.certificate is None:
                    break
                if improved.certificate["farkas"]:
                    refinements.append(improved.certificate)
                    lower = None
                    break
                if improved.lower <= lower:
                    break
                if improved.primal is not None:
                    split_inputs = tightened, improved.primal
                refinements.append(improved.certificate)
                gain = improved.lower - lower
                previous_box, lower = tightened.box, improved.lower
                if lower < -distance_cutoff and gain < -lower / 32:
                    break
            if refinements:
                proof = {"initial": proof, "refinements": refinements,"budgeted_boxes":True}
                last_result = proof, lower
                if lower is None or lower >= -distance_cutoff:
                    print(f"candidate distance refinement closed after {len(refinements)} steps", flush=True)
            if lower is not None and -F(1,2)<=lower < -distance_cutoff:
                refined=frame_distance_refinement(objective,lower)
                if refined is None:
                    proof={"previous":proof,"frame_distance":None}
                    last_result=proof,None
                else:
                    tighter=sdp.solve(refined[0],objective=terms,constant=offset,seconds=seconds)
                    if tighter.certificate and (tighter.certificate["farkas"] or tighter.lower>=-distance_cutoff):
                        proof={"previous":proof,"frame_distance":tighter.certificate}
                        last_result=proof,None if tighter.certificate["farkas"] else tighter.lower
        if kind=="distance" and SECANT_BALL.is_file() and last_result is not None:
            old,value=last_result
            ball=max((read_json(p) for p in (SECANT_BALL,RADIAL_BALL) if p.exists()),
                     key=lambda row:F(row["limit"]))
            if old is proof and value is not None and -F(ball["limit"])<=value < -distance_cutoff:
                bound=evaluate_secant(ball)
                require(bound is not None and F(ball["distance_upper"])==bound,"invalid secant ball")
                proof={"previous":proof,"secant":ball}
                last_result=proof,-bound
            elif old is proof and value is not None and -F(1,4)<=value < -distance_cutoff:
                limit=F((-value*1024).__ceil__(),1024)
                for mu in (F(16),F(64),F(4)):
                    bound=transverse_ball_bound(limit,mu,objective[0].box)
                    if bound is not None and bound<=distance_cutoff:
                        proof={"previous":proof,"local_transverse":[str(limit),str(mu)]}
                        last_result=proof,-bound
                        break
            if last_result[1] is not None and last_result[1]<-distance_cutoff and (
                    ARCHIVES/"seven_moment_fragments.json.gz").is_file():
                floors=selected_seven_floors(model.weak_mask)
                lifted=candidate_bound_model(setup,objective[0].box,
                                             with_seven_floors(table_bounds(),floors),allow_empty=True)
                if lifted is None:
                    proof={"fragment_distance":None,"seven_floors":floors}
                    last_result=proof,None
                else:
                    result=sdp.solve(lifted,objective=terms,constant=offset,seconds=seconds,ceiling=-F(ball["limit"]))
                    if result.certificate and (result.certificate["farkas"] or result.lower>=-F(ball["limit"])):
                        proof={"fragment_distance":result.certificate,"seven_floors":floors}
                        if result.certificate["farkas"]:
                            last_result=proof,None
                        elif result.lower>=-distance_cutoff:
                            last_result=proof,result.lower
                        else:
                            checked=evaluate_secant(ball)
                            require(checked is not None and checked==F(ball["distance_upper"]),"secant premise differs")
                            proof={"previous":proof,"secant":ball}
                            last_result=proof,-checked
        return proof

    def propose(kind,objective):
        nonlocal last_result
        if not ORDERED_BOX.is_file():
            return propose_on_box(kind,objective)
        rounds=len(ordered_supports(ORDERED_BOX,ORDERED_BOX.stat().st_mtime_ns))
        new=restrict_candidate_objective(kind,objective,rounds)
        if new is objective:
            return propose_on_box(kind,objective)
        if new is None:
            inner,value=None,None
        else:
            inner=propose_on_box(kind,new)
            if inner is None:
                return None
            require(last_result is not None and last_result[0] is inner,"ordered proposal lost its bound")
            value=last_result[1]
        result={"ordered_rounds":rounds,"inner":inner}
        last_result=result,value
        return result

    def checked(kind, objective, receipt):
        if last_result is not None and receipt is last_result[0]:
            return last_result[1]
        return replay_candidate_dual(kind, objective, receipt)

    def split_hint():
        return branch.k_choose_split(*split_inputs) if split_inputs is not None else None

    objectives = ("distance", "energy", "gram")
    if job is not None:
        node,inherited = job
        _,refs,local = loc._root_references(root,rigidity,POTENTIAL)
        box = loc._clip_order(inherited,root.order)
        Dmax = F(rigidity["D_max"])
        verdict = loc._analytic_leaf(root,box,POTENTIAL,refs,local,Dmax)
        receipt = None
        if verdict is not None:
            receipt = {"closure":verdict[0],"representative":verdict[1]}
        else:
            for kind in objectives:
                obj = loc._objective(root,box,refs,kind,0,model_for_box,sdp)
                proof = propose(kind,obj)
                if proof is None:
                    continue
                value = checked(kind,obj,proof)
                closure = loc._objective_leaf(kind,value,UPPER,Dmax,loc._gram_cutoff(rigidity))
                if closure is not None:
                    receipt = {"closure":closure,"representative":0,"objective":kind,"proof":proof,
                               "lower":None if value is None else str(value)}
                    break
        if receipt is None:
            edge,cut = split_hint() or loc._split(box)
            return {"split":[edge,str(cut)]}
        kind = {"excluded_energy":"dual","excluded_farkas":"farkas","order_infeasible":"order_infeasible",
                "excluded_distance":"dual"}.get(receipt["closure"],"localized")
        return {"node":CertNode(node,kind,certificate=str(node)).to_json(),"receipt":receipt}
    tree = candidate_tree(root, rigidity, baseline, model_for_box, propose, checked, split_hint,
                          max_nodes, objectives)
    atomic_archive(CANDIDATE, lambda out: loc.write_localization_tree(tree, out))
    print(f"localization leaves={len(tree['receipts'])} open=0", flush=True)



# Graph-invariant moment and harmonic Gram construction, using the common
# rho=3 univariate Morse and polynomial arithmetic from the heptamer.
from collections import defaultdict
from itertools import combinations_with_replacement, permutations, product
from run_morse7_rho3 import (
    colored_support, force_product_row, gamma_approx_error,
    moment_box_product, moment_code, polynomial_product, principal_blocks,
)


EDGE_COUNT = comb(N, 2)


@lru_cache(maxsize=64)
def marginal_grid(lo,hi):
    # Match the heptamer's 1024-bin outward Taylor enclosure, sharing the
    # radial evaluations between different multipliers on the same support.
    bins=1024
    points=[]
    curves=[]
    for j in range(bins+1):
        x=Interval.rational(F(j,bins))
        q=Interval.rational(lo+(hi-lo)*F(j,bins))
        points.append((x,POTENTIAL.energy_interval(q),POTENTIAL.virial_interval(q)))
        if j==bins:
            break
        z=Interval.rational(F(j,bins),F(j+1,bins))
        q=lo+(hi-lo)*z
        r=q.sqrt()
        u=POTENTIAL.u_interval(q)
        w=u.square()
        tau2=(9*(4*w-u)*r.reciprocal()+3*(u-2*w)*r.inverse_power(2)
              -(w-u)*r.inverse_power(3))/4
        curves.append((z,POTENTIAL.radial_hessian_intervals(q)[-1],tau2))
    return points,curves


@lru_cache(maxsize=256)
def cached_marginal_floor(lo,hi,coefficients,mass,virial):
    points,curves=marginal_grid(lo,hi)
    def evaluate(coeff,x):
        v=Interval.rational(0)
        for w in reversed(coeff):
            v=v*x+w
        return v
    samples=[(mass*e+virial*t-evaluate(coefficients,x)).bounds()[0] for x,e,t in points]
    second=[k*(k-1)*v for k,v in enumerate(coefficients) if k>=2]
    width=(hi-lo)**2
    bounds=[]
    for a,b,(x,e,t) in zip(samples,samples[1:],curves):
        curvature=width*(mass*e/4+virial*t)-evaluate(second,x)
        bounds.append(min(a,b)-max(F(0),curvature.bounds()[1])/(8*len(curves)**2))
    return min(bounds)


def marginal_floor(lo,hi,coefficients,mass,virial):
    return cached_marginal_floor(lo,hi,tuple(coefficients),mass,virial)


class MomentBox(tuple):
    """Immutable normalization shared by the many Gram-kernel cache lookups."""
    def __new__(cls,intervals):
        box=super().__new__(cls,intervals)
        box._hash=tuple.__hash__(box)
        return box

    def __hash__(self):
        return self._hash


@lru_cache(maxsize=128)
def moment_group(mask,fixed=()):
    require(len(fixed)==len(set(fixed)) and all(type(e) is int and 0<=e<EDGE_COUNT for e in fixed),
            "invalid fixed moment labels")
    return tuple(p for p in loc._graph_actions(N,mask) if all(p[e]==e for e in fixed))


@lru_cache(maxsize=64)
def moment_vertex_group(mask,fixed):
    pairs=census.edges(N)
    stars=[[e for e,p in enumerate(pairs) if i in p][:2] for i in range(N)]
    return tuple(tuple(next(iter(set(pairs[p[a]]) & set(pairs[p[b]]))) for a,b in stars) for p in moment_group(mask,fixed))


@lru_cache(maxsize=128)
def edge_orbits(mask,fixed=()):
    group=moment_group(mask,fixed)
    return sorted({tuple(sorted({p[i] for p in group})) for i in range(EDGE_COUNT)})


@lru_cache(maxsize=1)
def moment_orbits(mask=0, degree_limit=4, fixed=()):
    group=moment_group(mask,fixed)
    images = [tuple(1 << (3*e) for e in p) for p in group]
    ids, reps = {}, []
    for degree in range(degree_limit+1):
        for a in combinations_with_replacement(range(EDGE_COUNT),degree):
            if moment_code(a) in ids:
                continue
            idx = len(reps)
            reps.append(a)
            for p in images:
                ids[sum(p[e] for e in a)] = idx
    return ids,reps


def bounded_vectors(source,cap):
    # Form only the principal blocks that the solver will use. In
    # low-symmetry graphs the discarded off-block rows can exceed a GiB.
    for vectors,norms in source:
        if cap is None:
            yield vectors,norms
        else:
            for start in range(0,len(vectors),cap):
                yield vectors[start:start+cap],norms[start:start+cap]


def young_squares(ids, mons=None, classes=None, n_moments=None, involution=None,*,block_cap=None):
    """Propose polynomial bases by row symmetrization and column alternation."""
    import numpy as np
    pairs = base.census.edges(N)
    if mons is None:
        mons = [a for k in range(4) for a in combinations_with_replacement(range(EDGE_COUNT),k)]
    if classes is None:
        classes = [tuple(range(N))]
    if n_moments is None:
        n_moments = len(moment_orbits()[1])
    codes = [moment_code(a) for a in mons]
    index = {a:i for i,a in enumerate(mons)}
    multiplic = np.array([[ids[a+b] for b in codes] for a in codes],dtype=np.int32)
    @lru_cache(maxsize=5040)
    def action(p):
        edges = [pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
        return np.array([index[tuple(sorted(edges[e] for e in a))] for a in mons],dtype=np.int16)
    for vectors,norms in bounded_vectors(young_vectors(len(mons),classes,action,involution),block_cap):
        basis = [[[codes[i],int(a)] for i,a in zip(inds,coeff)] for inds,coeff in vectors]
        coefficients = []
        for i,(I,a) in enumerate(vectors):
            for j,(J,b) in enumerate(vectors[:i+1]):
                counts = np.bincount(multiplic[np.ix_(I,J)].ravel(),weights=np.outer(a,b).ravel(),
                                     minlength=n_moments)
                coefficients.append(-counts*(1 if i==j else np.sqrt(2))/(norms[i]*norms[j]))
        yield basis,norms,np.stack(coefficients)


def localizing_squares(basis_ids, ny, kind):
    # A normalized squared edge x lies in [0,1]. Multiply a square by
    # x or x(1-x) before averaging over the observed labeled configuration.
    class ShiftedMoments:
        def __init__(self, shift):
            self.shift = shift
        def __getitem__(self, code):
            return basis_ids[code+self.shift]
    mons = [a for k in range(3) for a in combinations_with_replacement(range(EDGE_COUNT),k)]
    classes = [(0,1),tuple(range(2,N))]
    exponents = {"edge_x":(1,), "edge_one_minus_x":(0,1), "edge_x_one_minus_x":(1,2)}[kind]
    sources = [young_squares(ShiftedMoments(k),mons,classes,ny) for k in exponents]
    for blocks in zip(*sources,strict=True):
        basis,norms,coeff = blocks[0]
        if len(blocks)>1:
            require(basis == blocks[1][0],"inconsistent localizing basis")
            coeff = coeff-blocks[1][2]
        yield basis,norms,coeff


def young_vectors(size,classes,action,involution=None):
    import numpy as np
    from scipy.linalg import qr
    def swap(i,j):
        permutation = list(range(N))
        permutation[i],permutation[j] = j,i
        return action(tuple(permutation))

    def row_orbit(columns, generators, start):
        orbit = {start}
        pending = [start]
        while pending:
            i = pending.pop()
            for g in generators:
                j = int(g[i])
                if j not in orbit:
                    orbit.add(j)
                    pending.append(j)
        columns[list(orbit)] = True
        return sorted(orbit)
    def partitions(n,maxpart):
        if not n:
            yield ()
        for k in range(min(n,maxpart),0,-1):
            for tail in partitions(n-k,k):
                yield (k,*tail)
    for shapes in product(*(partitions(len(c), len(c)) for c in classes)):
        rows, cols = [], []
        for vertices, parts in zip(classes, shapes):
            tableau, pos = [], 0
            for k in parts:
                tableau.append(tuple(vertices[pos:pos+k]))
                pos += k
            rows.extend(tableau)
            cols.extend(tuple(row[j] for row in tableau if len(row)>j) for j in range(parts[0]))
        generators = [swap(i,j) for row in rows for i,j in zip(row,row[1:])]
        seen = np.zeros(size,bool)
        vectors = []
        for i in range(size):
            if seen[i]:
                continue
            v = np.zeros(size)
            v[row_orbit(seen,generators,i)] = 1
            for col in cols:
                for k in range(1,len(col)):
                    # Insertion cosets build the alternating sum over S_(k+1)
                    # from an already alternating vector on the first k slots.
                    part = v
                    total = part.copy()
                    for j in range(k-1,-1,-1):
                        part = -part[swap(col[j],col[j+1])]
                        total += part
                    v = total
                    if not v.any():
                        break
                if not v.any():
                    break
            if v.any():
                vectors.append(v)
        if not vectors:
            continue
        raw = np.stack(vectors,axis=1)
        spaces = [raw]
        if involution is not None:
            reflected=raw[action(involution)]
            spaces=[raw+reflected,raw-reflected]
        for data in spaces:
            norms=np.linalg.norm(data,axis=0)
            data=data[:,norms>0]
            norms=norms[norms>0]
            if not len(norms):
                continue
            _,R,pivot=qr(data/norms,mode="economic",pivoting=True)
            chosen=pivot[:sum(abs(R.diagonal())>1.e-8)]
            vectors=[(v.nonzero()[0],v[v!=0]) for v in data[:,chosen].T]
            yield vectors,norms[chosen]


@lru_cache(maxsize=1024)
def colored_minor(box, rows, cols, anchor=0):
    pairs = base.census.edges(N)
    entries = {}
    for i in rows:
        for j in cols:
            terms = defaultdict(int)
            for a,b,sign in ((anchor,i,1),(anchor,j,1),(i,j,-1)):
                if a != b:
                    e = pairs.index(tuple(sorted((a,b))))
                    lo, hi = box[e]
                    terms[0] += sign*int(4096*lo)
                    terms[moment_code([e])] += sign*int(4096*(hi-lo))
            entries[i,j] = dict(terms)
    total = defaultdict(int)
    for p in permutations(cols):
        sign = (-1)**sum(i>j for i,j in combinations(p,2))
        t = {0:sign}
        for i,j in zip(rows,p):
            t = polynomial_product(t,entries[i,j])
        for k,v in t.items():
            total[k] += v
    return {k:v for k,v in total.items() if v}


def colored_classes(mask):
    pairs = base.census.edges(N)
    def twins(i,j):
        return all((mask>>pairs.index(tuple(sorted((i,k)))) ^
                    mask>>pairs.index(tuple(sorted((j,k))))) & 1 == 0
                   for k in range(N) if k not in (i,j))
    return sorted({tuple(j for j in range(N) if j==i or twins(i,j)) for i in range(N)})


@lru_cache(maxsize=8192)
def harmonic_kernel(box,kind,i,j):
    """Integer-scaled Gram entries of centered positions or real spherical harmonics."""
    pairs=base.census.edges(N)
    def distance(i,j):
        if i==j:
            return {}
        e=pairs.index(tuple(sorted((i,j))))
        a,b=box[e]
        return {0:int(a*4096),moment_code([e]):int((b-a)*4096)}
    def combine(*pieces):
        out=defaultdict(int)
        for weight,poly in pieces:
            for k,c in poly.items():
                out[k]+=weight*c
        return {k:v for k,v in out.items() if v}
    if kind=="center":
        pieces=[(-N**2,distance(i,j))]
        pieces.extend((N,distance(i,k)) for k in range(N))
        pieces.extend((N,distance(j,k)) for k in range(N))
        pieces.extend((-2,distance(a,b)) for a,b in pairs)
        return combine(*pieces)
    a,b=pairs[i]
    c,d=pairs[j]
    twice_dot=combine((1,distance(a,d)),(1,distance(b,c)),(-1,distance(a,c)),(-1,distance(b,d)))
    d2=polynomial_product(twice_dot,twice_dot)
    norm=polynomial_product(distance(a,b),distance(c,d))
    if kind=="tensor":
        return combine((3,d2),(-4,norm))
    base.require(kind=="harmonic4","invalid harmonic kernel")
    return combine((35,polynomial_product(d2,d2)),(-120,polynomial_product(d2,norm)),
                   (48,polynomial_product(norm,norm)))


EXTERIOR_KINDS = ("area", "volume", "harmonic3", "harmonic5", "harmonic6")


def polynomial_sum(*parts):
    result = defaultdict(int)
    for factor,poly in parts:
        for key,value in poly.items():
            result[key] += factor*value
    return {key:value for key,value in result.items() if value}


@lru_cache(maxsize=6000)
def exterior_kernel(box,kind,i,j,axis=None):
    size = 7 if len(box)==21 else N
    pairs = census.edges(size)
    def q(a,b):
        if a==b:
            return {}
        e = pairs.index(tuple(sorted((a,b))))
        lo,hi = box[e]
        return {0:int(lo*4096),moment_code([e]):int((hi-lo)*4096)}
    def dot(a,b,c,d):
        return polynomial_sum((1,q(a,d)),(1,q(b,c)),(-1,q(a,c)),(-1,q(b,d)))
    mul = polynomial_product
    if kind in ("area","volume"):
        dim = 2 if kind == "area" else 3
        vectors = tuple(combinations(range(1,size),dim))
        row,col = vectors[i],vectors[j]
        pieces = []
        for perm in permutations(col):
            sign = (-1)**sum(a>b for a,b in combinations(perm,2))
            poly = {0:1}
            for a,b in zip(row,perm,strict=True):
                poly = mul(poly,dot(0,a,0,b))
            pieces.append((sign,poly))
        return polynomial_sum(*pieces)
    if kind in ("plane_tensor","plane_harmonic3"):
        a,b = pairs[axis]
        # h(v,w) = 4 |b-a|² times the dot product after projection
        # onto the plane normal to b-a (in scaled distance coordinates).
        def transverse(v,w):
            return polynomial_sum((2,mul(q(a,b),dot(a,v,a,w))),
                                  (-1,mul(dot(a,b,a,v),dot(a,b,a,w))))
        h = transverse(i,j)
        radial=mul(transverse(i,i),transverse(j,j))
        if kind=="plane_harmonic3":
            # Real inner product of the cubed complex coordinates in the
            # transverse plane, using cos(3t)=4*cos(t)^3-3*cos(t).
            return mul(h,polynomial_sum((4,mul(h,h)),(-3,radial)))
        return polynomial_sum((2,mul(h,h)),(-1,radial))
    a,b=pairs[i]
    c,d=pairs[j]
    h = dot(a,b,c,d)
    if kind == "direction":
        return h
    z = mul(q(a,b),q(c,d))
    h2,z2 = mul(h,h),mul(z,z)
    if kind == "harmonic3":
        return mul(h,polynomial_sum((5,h2),(-12,z)))
    h4 = mul(h2,h2)
    if kind == "harmonic5":
        return mul(h,polynomial_sum((63,h4),(-280,mul(h2,z)),(240,z2)))
    require(kind=="harmonic6","unexpected harmonic degree")
    return polynomial_sum((231,mul(h4,h2)),(-1260,mul(h4,z)),(1680,mul(h2,z2)),(-320,mul(z,z2)))


def exterior_degree(kind):
    return {"direction":1,"plane_tensor":4,"plane_harmonic3":6,"area":2,"volume":3,"harmonic3":3,"harmonic5":5,"harmonic6":6}[kind]


def exterior_squares(box,kind,basis_ids,ny,degree=6,*,axis=None,labels=None):
    import numpy as np
    size=7 if len(box)==21 else N
    slots=comb(size-1,2) if kind=="area" else comb(size-1,3) if kind=="volume" else len(box)
    scale = (2*4096)**exterior_degree(kind)
    if labels is None:
        labels = [(i,-1) for i in range(slots)]
        if exterior_degree(kind)<=min(3,degree-2):
            labels.extend((i,0) for i in range(slots))
    rows = []
    for pos,(i,e) in enumerate(labels):
        for j,f in labels[:pos+1]:
            row = np.zeros(ny)
            shift = harmonic_offset(e)+harmonic_offset(f)
            for key,v in exterior_kernel(box,kind,i,j,axis).items():
                row[basis_ids[key+shift]] -= v/scale
            rows.append(row*(1 if (i,e)==(j,f) else np.sqrt(2)))
    yield [[[[i,e],1]] for i,e in labels],np.ones(len(labels)),np.stack(rows)


def harmonic_scaling(kind):
    return {"center":(2*N**2)*4096,"tensor":4*4096**2,"harmonic4":16*4096**4}[kind]


def harmonic_offset(edge):
    return 0 if edge<0 else (1+edge//EDGE_COUNT)*moment_code([edge%EDGE_COUNT])


@lru_cache(maxsize=16)
def singleton_involution(mask):
    classes=colored_classes(mask)
    fixed={i for g in classes if len(g)>1 for i in g}
    pairs=base.census.edges(N)
    for p in permutations(range(N)):
        if all(i==j for i,j in enumerate(p)) or any(p[i]!=i for i in fixed):
            continue
        if all(p[p[i]]==i for i in range(N)) and all(
                (mask>>e&1)==(mask>>pairs.index(tuple(sorted((p[i],p[j]))))&1)
                for e,(i,j) in enumerate(pairs)):
            return p
    return None


def harmonic_squares(mask,box,kind,basis_ids,ny,extended,*,block_cap=None):
    import numpy as np
    from scipy.sparse import csr_matrix
    vertex=kind=="center"
    slots=range(N if vertex else EDGE_COUNT)
    labels=[(i,e) for i in slots for e in ([-1] if kind=="harmonic4" else range(-1,(2*EDGE_COUNT) if extended else EDGE_COUNT))]
    index={x:i for i,x in enumerate(labels)}
    pairs=base.census.edges(N)
    @lru_cache(maxsize=256)
    def action(p):
        edges=[pairs.index(tuple(sorted((p[a],p[b])))) for a,b in pairs]
        return np.asarray([index[p[i] if vertex else edges[i],-1 if e<0 else EDGE_COUNT*(e//EDGE_COUNT)+edges[e%EDGE_COUNT]]
                           for i,e in labels],dtype=np.int16)
    if mask == 0:
        permutations_used = []
        for i in range(N-1):
            p=list(range(N))
            p[i],p[i+1]=p[i+1],p[i]
            permutations_used.append(tuple(p))
    else:
        permutations_used = [p for p in permutations(range(N))
                             if all((mask>>e&1)==(mask>>pairs.index(tuple(sorted((p[i],p[j]))))&1)
                                    for e,(i,j) in enumerate(pairs))]
    group=np.stack([action(p) for p in permutations_used])
    size=len(labels)
    orbs=np.full((size,size),-1,dtype=np.int32)
    rr,cc,values=[],[],[]
    count=0
    for i in range(size):
        for j in range(i+1):
            if orbs[i,j]>=0:
                continue
            a,e=labels[i]
            b,f=labels[j]
            k=harmonic_offset(e)+harmonic_offset(f)
            poly=harmonic_kernel(box,kind,a,b)
            for mon,value in poly.items():
                rr.append(count)
                cc.append(basis_ids[k+mon])
                values.append(value/harmonic_scaling(kind))
            if mask == 0:
                pending = [(i,j)]
                orbs[i,j]=orbs[j,i]=count
                while pending:
                    u,v=pending.pop()
                    for g in group:
                        h,k=int(g[u]),int(g[v])
                        if orbs[h,k]<0:
                            orbs[h,k]=orbs[k,h]=count
                            pending.append((h,k))
            else:
                I,J=group[:,i],group[:,j]
                orbs[I,J]=orbs[J,I]=count
            count+=1
    matrix=csr_matrix((values,(rr,cc)),shape=(count,ny))
    directions=young_vectors(size,colored_classes(mask),action,singleton_involution(mask))
    for vectors,norms in bounded_vectors(directions,block_cap):
        basis=[[[list(labels[i]),int(a)] for i,a in zip(inds,coeff)] for inds,coeff in vectors]
        cs=[]
        for i,(I,a) in enumerate(vectors):
            for j,(J,b) in enumerate(vectors[:i+1]):
                h=np.bincount(orbs[np.ix_(I,J)].ravel(),weights=np.outer(a,b).ravel(),minlength=count)
                cs.append(-(h@matrix)*(1 if i==j else np.sqrt(2))/(norms[i]*norms[j]))
        yield basis,norms,np.stack(cs)


def approximate_force(box,i,k,profiles):
    """Twice the projected nodal force, with a uniform absolute remainder."""
    pairs=base.census.edges(N)
    def edge(i,j):
        return pairs.index(tuple(sorted((i,j))))
    def q(i,j,sign=1):
        if i==j:
            return {}
        e=edge(i,j)
        lo,hi=box[e]
        return {0:sign*lo,moment_code([e]):sign*(hi-lo)}
    out=defaultdict(F)
    error=0
    for j in range(N):
        if i==j:
            continue
        e=edge(i,j)
        dot=defaultdict(F)
        for part in (q(i,k),q(i,j),q(j,k,-1)):
            for m,v in part.items():
                dot[m]+=v
        coeffs=profiles[box[e]]
        poly={a*moment_code([e]):c for a,c in enumerate(coeffs)}
        for m,v in polynomial_product(poly,dot).items():
            out[m]+=v
        low=dot[0]+sum(min(0,c) for m,c in dot.items() if m)
        high=dot[0]+sum(max(0,c) for m,c in dot.items() if m)
        error+=max(abs(low),abs(high))*gamma_approx_error(*box[e],coeffs)
    return dict(out),error


def marginal_force_row(box,i,k,profile,sign,centered):
    # Extract the exact univariate q*gamma (=tau) before approximating
    # gamma times the remaining difference of squared distances.
    pairs=census.edges(N)
    def edge(a,b):
        return pairs.index(tuple(sorted((a,b))))
    def q(e):
        a,b=box[e]
        return {0:a,moment_code((e,)):b-a}
    terms=defaultdict(F)
    tau=[F(0)]*EDGE_COUNT
    ik=edge(i,k)
    for j in range(N):
        if j==i:
            continue
        e=edge(i,j)
        if j==k:
            tau[e]+=2*sign
            continue
        jk=edge(j,k)
        c=(sum(box[ik])-sum(box[jk]))/sum(box[e]) if centered else F(0)
        c=F(round(4096*c),4096)
        diff=polynomial_sum((1,q(ik)),(-1,q(jk)),(-c,q(e)))
        tau[e]+=sign*(1+c)
        p=profile[box[e]]
        fit={m*moment_code((e,)):a for m,a in enumerate(p)}
        for m,a in polynomial_product(fit,diff).items():
            terms[m]+=sign*a
        low=diff.get(0,0)+sum(min(0,a) for m,a in diff.items() if m)
        high=diff.get(0,0)+sum(max(0,a) for m,a in diff.items() if m)
        # A chord bounds |diff| above on its whole interval.
        slope=(abs(high)-abs(low))/(high-low) if high!=low else F(0)
        error=gamma_approx_error(*box[e],p)
        for m,a in diff.items():
            terms[m]-=error*slope*a
        terms[0]-=error*(abs(low)-slope*low)
    return dict(terms),tau


@lru_cache(maxsize=16)
def colored_subsets(mask, physical_mask=None):
    physical_mask = mask if physical_mask is None else physical_mask
    orbits=edge_orbits(mask)
    pairs=base.census.edges(N)
    out={}
    for n in SIZES:
        for keep in combinations(range(N),n):
            edges={pairs.index(p) for p in combinations(keep,2)}
            counts=tuple(len(edges.intersection(o)) for o in orbits)
            simple= -len(edges)+(1-TAU)*sum(physical_mask>>e&1 for e in edges)
            out[counts]=max(LOWER[n],simple)
    return tuple(sorted(out.items()))


@lru_cache(maxsize=32)
def sinc_majorant(lo,hi,t):
    """Upper quartic for sinc(t sqrt(q)), using rational polynomial bounds."""
    from math import factorial
    # Integrate the even Taylor upper bound for cos from 0 to 1.
    # The resulting even truncation bounds sinc on the whole real axis.
    degree=20
    coeff=[sum(F((-1)**k*comb(k,j),factorial(2*k+1))*t**(2*k)
               *lo**(k-j)*(hi-lo)**j for k in range(j,degree+1)) for j in range(degree+1)]
    nodes=(F(0),F(1,8),F(1,2),F(7,8),F(1))
    interpolant=[F(0)]*5
    for x in nodes:
        basis=[F(1)]
        for y in nodes:
            if x!=y:
                basis=[(a-y*b)/(x-y) for a,b in zip([0,*basis],[*basis,0],strict=True)]
        val=sum(c*x**i for i,c in enumerate(coeff))
        for i,c in enumerate(basis):
            interpolant[i]+=val*c
    interpolant=[F(round(c*(1<<32)),1<<32) for c in interpolant]
    remainder=[c-(interpolant[i] if i<5 else 0) for i,c in enumerate(coeff)]
    upper=F(0)
    for cell in range(8):
        # In Bernstein form the polynomial lies between its extreme coefficients.
        a=F(cell,8)
        power=[sum(remainder[k]*comb(k,j)*a**(k-j) for k in range(j,degree+1))/8**j
               for j in range(degree+1)]
        upper=max(upper,*(sum(power[j]*F(comb(i,j),comb(degree,j)) for j in range(i+1))
                          for i in range(degree+1)))
    interpolant[0]+=F((upper*(1<<32)).__ceil__(),1<<32)
    return tuple(interpolant)


@lru_cache(maxsize=32)
def support_polynomial(box, data):
    # Nonnegative physical polynomials used as localizers for squared
    # affine functions of the normalized edges on the all-strong sublevel.
    family, coeffs = data
    lo,hi = box[0]
    require(all(interval == (lo,hi) for interval in box), "all-strong support is not invariant")
    if family.startswith("spherical_average_"):
        t=F(family.removeprefix("spherical_average_"))
        require(not coeffs and t in (F(7,2),F(4),F(9,2),F(5),F(11,2),F(6)),
                "invalid spherical average localizer")
        majorant=sinc_majorant(lo,hi,t)
        poly=defaultdict(F,{0:F(N)})
        # Integrating |sum_i exp(i t u.x_i)|^2 over the unit sphere gives
        # N + 2 sum_(i<j) sinc(t r_ij) >= 0, before orbit averaging.
        for e in range(EDGE_COUNT):
            for k,c in enumerate(majorant):
                poly[k*moment_code((e,))]+=2*c
        return dict(poly)
    if family in ("triangle_area","tetrahedron_volume"):
        require(not coeffs,"unexpected coefficients in a simplex localizer")
        kind="area" if family=="triangle_area" else "volume"
        divisor=(2*4096)**exterior_degree(kind)
        return {k:F(c,divisor) for k,c in exterior_kernel(box,kind,0,0).items()}
    if family.startswith("edge_pair_"):
        require(len(coeffs)==2 and all(type(k) is int and k in (0,1) for k in coeffs)
                and family in ("edge_pair_adjacent","edge_pair_disjoint"),"invalid edge product localizer")
        f=census.edges(N).index((0,2) if family=="edge_pair_adjacent" else (2,3))
        pos=tuple(e for e,b in zip((0,f),coeffs) if b)
        neg=tuple(e for e,b in zip((0,f),coeffs) if not b)
        return moment_box_product(pos,neg)
    require(len(coeffs)==5 and family in ("total_energy","seven_energy","six_energy",
                                          "virial_pos","virial_neg"), "invalid localizer polynomial")
    coefficients = tuple(map(F,coeffs))
    if family == "total_energy":
        multiplier,virial,constant,vertices = 1,0,UPPER,range(N)
    elif family == "seven_energy" or family == "six_energy":
        k = 7 if family == "seven_energy" else 6
        multiplier,virial,constant,vertices = -1,0,-LOWER[k],range(k)
    else:
        multiplier,virial,constant,vertices = 0,1 if family=="virial_pos" else -1,F(0),range(N)
    # floor <= multiplier*V + virial*tau - polynomial(x). For the
    # full cluster use E<=U and total virial zero. For an induced cluster
    # use -E <= -L. In each case constant - sum(polynomial+floor) >= 0.
    floor = marginal_floor(lo,hi,coefficients,multiplier,virial)
    floor = F((floor*2**35).__floor__(),2**35)
    poly = defaultdict(F)
    poly[0] = constant
    for pair in combinations(vertices,2):
        code = moment_code([census.edges(N).index(pair)])
        poly[0] -= floor
        for k,c in enumerate(coefficients):
            poly[k*code] -= c
    return {m:c for m,c in poly.items() if c}


def proposed_localizers(box):
    import numpy as np
    from numpy.polynomial import Chebyshev,Polynomial
    lo,hi = box[0]
    for family,m,v in (("total_energy",1,0),("seven_energy",-1,0),("six_energy",-1,0),
                       ("virial_pos",0,1),("virial_neg",0,-1)):
        def profile(x):
            r=np.sqrt(float(lo)+float(hi-lo)*x)
            u=np.exp(float(RHO)*(1-r))
            return m*(u*u-2*u)+v*r*u*(u-1)
        coeffs=Chebyshev.interpolate(profile,4,domain=[0,1]).convert(kind=Polynomial).coef
        yield family,tuple(str(F(round(float(c)*2**24),2**24)) for c in coeffs)


def support_square_block(poly,basis_ids,ny,edge_count=EDGE_COUNT,*,codes=None):
    import numpy as np
    codes = [0]+[moment_code([e]) for e in range(edge_count)] if codes is None else codes
    basis = [[[code,1]] for code in codes]
    rows = []
    for i,first in enumerate(codes):
        for j,second in enumerate(codes[:i+1]):
            v=np.zeros(ny)
            for m,c in poly.items():
                v[basis_ids[first+second+m]] -= float(c)
            rows.append(v*(1 if i==j else np.sqrt(2)))
    yield basis,np.ones(len(codes)),np.stack(rows)


def geometry_square_blocks(box,basis_ids,ny):
    # The subgroup fixing each multiplier permutes the monomial basis. Every
    # resulting Gram block consists of sums of physical nonnegative squares.
    specs=[("triangle_area",(),((0,1,2),tuple(range(3,N))),2),
           ("tetrahedron_volume",(),((0,1,2,3),tuple(range(4,N))),1)]
    for family,classes in (("edge_pair_adjacent",((0,),(1,),(2,),tuple(range(3,N)))),
                           ("edge_pair_disjoint",((0,1),(2,3),tuple(range(4,N))))):
        for signs in ((0,0),(0,1),(1,1)):
            specs.append((family,signs,classes,2))
    class Shift:
        def __init__(self,key):
            self.key=key
        def __getitem__(self,m):
            return basis_ids[self.key+m]
    for family,params,classes,degree in specs:
        poly=support_polynomial(box,(family,params))
        mons=[a for k in range(degree+1) for a in combinations_with_replacement(range(EDGE_COUNT),k)]
        def blocks():
            generators=[young_squares(Shift(key),mons,classes,ny) for key in poly]
            for rows in zip(*generators,strict=True):
                basis,norms,_=rows[0]
                require(all(basis==b for b,_,_ in rows),"inconsistent geometric Gram basis")
                yield basis,norms,sum(float(c)*data for c,(_,_,data) in zip(poly.values(),rows,strict=True))
        yield family,params,blocks()


def maximum_edge_row(box,e,pos,neg):
    require(0<e<EDGE_COUNT and len(pos)+len(neg)<=2 and all(type(f) is int and 0<=f<EDGE_COUNT
            for f in (*pos,*neg)),"invalid maximum-edge order row")
    a,b=box[e]
    c,d=box[0]
    diff={0:a-c,moment_code([e]):b-a,moment_code([0]):c-d}
    return polynomial_product(diff,moment_box_product(pos,neg))


def moment_geometry(size):
    if size == N:
        return sys.modules[__name__]
    require(size==7,"unsupported fragment size")
    import run_morse7_rho3
    return run_morse7_rho3


def inductive_moment_subsets(size,mask,physical_mask,seven):
    # Each row is averaged over every relabeling in the selected group.
    # Two subsets with the same orbit counts give the same averaged left
    # side, even when they induce different graphs, so both bounds apply.
    orbits=moment_geometry(size).edge_orbits(mask)
    bounds=with_seven_floors(table_bounds(),seven)
    rows={}
    for k,g,edges in induced(size,physical_mask,tuple(k for k in SIZES if k<size)):
        counts=tuple(len(set(edges).intersection(o)) for o in orbits)
        lower=max(LOWER[k],-len(edges)+(1-TAU)*g.bit_count())
        if bounds[k,g] is not None:
            lower=max(lower,bounds[k,g])
        rows[counts]=max(rows.get(counts,lower),lower)
    return tuple(sorted(rows.items()))


def coarse_graph_tag(mask):
    # Keep a matching, star or triangle of weak edges. The other labels
    # are averaged, retaining their exact weak/strong counts in each orbit.
    pairs=census.edges(N)
    weak=[e for e in range(EDGE_COUNT) if mask>>e&1]
    best=(0,0,0)
    tag=0
    for size in range(1,min(4,len(weak))+1):
        for subset in combinations(weak,size):
            degrees=Counter(v for e in subset for v in pairs[e])
            if not (max(degrees.values()) in (1,size) or (size==3 and len(degrees)==3)):
                continue
            trial=sum(1<<e for e in subset)
            group_size=len(loc._graph_actions(N,trial))
            if group_size<96:
                continue
            orbits=edge_orbits(trial)
            impurity=sum(F(n*(len(o)-n),len(o)) for o in orbits for n in [sum(mask>>e&1 for e in o)])
            score=(size,-impurity,group_size)
            if score>best:
                best,tag=score,trial
    return tag


def mixed_orbit_domain(inst,tag,physical,cell_box=None,*,fixed=()):
    require(inst.n==N and 0<=physical<1<<EDGE_COUNT and 0<=tag<1<<EDGE_COUNT,
            "unrelated coarse weak graph")
    raw=colored_support(cell_box if cell_box is not None else sdp.initial_box(inst,physical))
    support=list(raw)
    masses=[]
    for orbit in edge_orbits(tag,fixed):
        counts=Counter(raw[e] for e in orbit)
        mixture=[(v,a,b) for (a,b),v in sorted(counts.items())]
        masses.append(mixture)
        box=min(a for _,a,b in mixture),max(b for _,a,b in mixture)
        for e in orbit:
            support[e]=box
    return tuple(support),masses


def mixed_orbit_subsets(tag,physical,seven,cell_box=None,*,fixed=()):
    orbits=edge_orbits(tag,fixed)
    bounds=with_seven_floors(table_bounds(),seven)
    grouped=defaultdict(list)
    for k,g,subset in induced(N,physical,SIZES):
        edges=set(subset)
        counts=tuple(len(edges.intersection(o)) for o in orbits)
        simple=max(LOWER[k],-len(edges)+(1-TAU)*g.bit_count())
        bound=bounds[k,g]
        if k==7 and cell_box is not None and str(g) in proved_fragment_profiles():
            label,image=fragment_profile_embedding(physical,subset)
            require(label==g,"unrelated colored fragment")
            floor,costs=fragment_marginals(instance_from_setup(read_json(SETUP)),g)
            if all(costs[j][0][0]<=cell_box[e][0]<=cell_box[e][1]<=costs[j][0][1]
                   for e,j in zip(subset,image,strict=True)):
                gain=sum(fragment_cell_excess(*costs[j],*cell_box[e]) for e,j in zip(subset,image,strict=True))
                simple=max(simple,floor+gain)
        grouped[counts].append(simple if bound is None else max(simple,bound))
    # Each class of subsets is invariant under Aut(tag). On summing its
    # individual bounds, every edge in an orbit has equal multiplicity.
    return tuple(sorted((counts,sum(values)/len(values)) for counts,values in grouped.items()))


SHELL_SCALE = 4096
SHELL_SLICES = 128


def shell_box(instance, mask):
    """A labeled outer-shell graph inside the all-strong physical graph."""
    lo,hi = sdp.initial_box(instance,0)[0]
    cut = diameter_intervals(instance)[0][1]
    return tuple((cut,hi) if mask>>e&1 else (lo,cut) for e in range(EDGE_COUNT))


@lru_cache(maxsize=512)
def shell_curve_grid(a,b):
    # a and b are outward-rounded integer endpoints in units of 1/SHELL_SCALE.
    # Points below are exact multiples of 1/Q. Store lower endpoint values and
    # upper second derivatives to bound the interpolation error on each cell.
    Q = SHELL_SCALE*SHELL_SLICES
    points = []
    curvatures = []
    for j in range(SHELL_SLICES+1):
        x = a*SHELL_SLICES+j*(b-a)
        q = Interval.rational(F(x,Q))
        E = POTENTIAL.energy_interval(q).bounds()[0]
        tl,th = POTENTIAL.virial_interval(q).bounds()
        points.append((x,(Q*Q*E).__floor__(),(Q*Q*tl).__floor__(),(Q*Q*th).__ceil__()))
        if j==SHELL_SLICES:
            break
        cell = Interval.rational(F(x,Q),F(x+b-a,Q))
        rad = cell.sqrt()
        u = POTENTIAL.u_interval(cell)
        w = u.square()
        tau2 = (9*(4*w-u)/rad+3*(u-2*w)/cell-(w-u)*rad.inverse_power(3))/4
        E2 = POTENTIAL.radial_hessian_intervals(cell)[2]/4
        curvatures.append((E2.bounds()[1].__ceil__(),max(map(abs,tau2.bounds())).__ceil__()))
    return points,curvatures


def shell_quadratic_bins(a,b,t,tc,tcc,h):
    points,curvatures = shell_curve_grid(a,b)
    S,K = SHELL_SCALE,SHELL_SLICES
    values = [S*E+h*(tl if h>=0 else th)-t*x*x+2*K*tc*x-K*K*tcc for x,E,tl,th in points]
    # Lower chord error is at most max(f'',0) * step^2/8.
    return tuple(8*min(left,right)-(b-a)**2*max(0,S*ec+abs(h)*tc-2*t)
                 for left,right,(ec,tc) in zip(values,values[1:],curvatures))


@lru_cache(maxsize=131072)
def shell_quadratic_floor(a,b,t,tc,tcc,h):
    return F(min(shell_quadratic_bins(a,b,t,tc,tcc,h)),8*SHELL_SCALE*(SHELL_SCALE*SHELL_SLICES)**2)


def shell_characteristic(centers,n,weights=None):
    # In the basis e_i-e_last, weighted centering gives the action on
    # 1-perp of -(diag(w)-ww^T/sum(w)) C / 2. Its eigenvalues equal
    # those of the symmetric weighted centered Gram, scaled here by 2 sum(w) S.
    weights=(1,)*n if weights is None else weights
    total_weight=sum(weights)
    C = [[0]*n for _ in range(n)]
    for (i,j),c in zip(census.edges(n),centers,strict=True):
        C[i][j]=C[j][i]=c
    sums = [sum(w*c for w,c in zip(weights,column,strict=True)) for column in zip(*C)]
    M = [[weights[i]*(-total_weight*(C[i][j]-C[i][-1])+sums[j]-sums[-1])
          for j in range(n-1)] for i in range(n-1)]
    columns = list(zip(*M))
    power = M
    traces = []
    coeff = [1]
    for k in range(1,n):
        traces.append(sum(power[i][i] for i in range(n-1)))
        total = sum(a*b for a,b in zip(coeff,reversed(traces),strict=True))
        require(total%k==0,"nonintegral Newton identity")
        coeff.append(-total//k)
        if k<n-1:
            power=[[sum(a*b for a,b in zip(row,col)) for col in columns] for row in power]
    return coeff


def shell_greater_roots(coeff, shift):
    # Horner translation p(x+shift). All roots are real, so Descartes'
    # sign variations give the exact positive-root count with multiplicities.
    translated=[coeff[0]]
    for a in coeff[1:]:
        translated=[translated[0],*(v+shift*u for u,v in zip(translated,translated[1:])),
                    shift*translated[-1]+a]
    signs=[v>0 for v in translated if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))


def shell_rank_distance(centers,lower,n,weights=None):
    """Lower bound on the squared distance from a hollow reference matrix to Euclidean pair data."""
    require(D+2<=n<=N and len(centers)==comb(n,2) and len(lower)==n-1-D
            and all(type(v) is int for v in [*centers,*lower]),"invalid shell rank data")
    weights=(1,)*n if weights is None else weights
    require(len(weights)==n and all(type(w) is int and w>0 for w in weights),"invalid vertex masses")
    coeff=shell_characteristic(centers,n,weights)
    ranges=[]
    for i,a in enumerate(lower):
        b=a+3
        require(shell_greater_roots(coeff,a)>=n-1-i and shell_greater_roots(coeff,b)<=n-2-i,
                "reference Gram eigenvalue outside its bracket")
        ranges.append((a,b))
    def minimum_square(a,b):
        return max(a,-b,0)**2
    # For the centered Gram error H the squared pair error equals
    # 2||H||_F^2 + n sum H_ii^2 + tr(H)^2 >= 2(||H||_F^2+tr(H)^2).
    # Eigenvalue ordering bounds ||H||_F^2 below by the squared spectral
    # differences. Relax the top D differences to arbitrary real numbers.
    # Minimizing their squares plus the trace term gives (sum tail)^2/(D+1).
    tail=sum(minimum_square(a,b) for a,b in ranges)
    trace=minimum_square(sum(a for a,_ in ranges),sum(b for _,b in ranges))
    # For masses w, H is the weighted centered Gram error. The diagonal
    # term becomes sum(w)*sum(H_ii^2/w_i), still at least tr(H)^2.
    # The left side is now sum_{i<j} w_i*w_j*(q_ij-c_ij)^2.
    return 2*(tail+F(trace,D+1))/(2*sum(weights)*SHELL_SCALE)**2


def shell_rank_floor(box,proof):
    """Sum scalar minima using the rank bound and the stationary dilation identity."""
    centers,t,h,lower,*extra=proof
    require(type(t) is int and t>=0 and type(h) is int,"invalid shell scalar multipliers")
    spectral_centers=centers
    penalty=F(0)
    if extra:
        shifts,=extra
        require(len(shifts)==N and all(type(s) is int for s in shifts) and sum(shifts)==0,
                "invalid centered diagonal shift")
        spectral_centers=[c+shifts[i]+shifts[j] for c,(i,j) in zip(centers,census.edges(N),strict=True)]
        # H is the centered Gram error and Z = J diag(z) J for sum z = 0.
        # Completing the diagonal square in n ||diag(H)-tr(H)/n||² gives
        # ||dq||² >= 2 (||H-Z||² + tr(H-Z)²) - 2 ||z||².
        penalty=F(2*sum(s*s for s in shifts),SHELL_SCALE**2)
    distance=shell_rank_distance(spectral_centers,lower,N)-penalty
    return F(t,SHELL_SCALE)*distance+sum(
        shell_quadratic_floor((a*SHELL_SCALE).__floor__(),(b*SHELL_SCALE).__ceil__(),t,t*c,t*c*c,h)
        for (a,b),c in zip(box,centers,strict=True))


@lru_cache(maxsize=4)
def shell_edge_matrices(n=N):
    import numpy as np
    from scipy.linalg import helmert
    H=helmert(n)
    return np.array([-(np.outer(H[:,i],H[:,j])+np.outer(H[:,j],H[:,i]))/2 for i,j in census.edges(n)])


def propose_shell_rank(box,*,size=N,stationary=True):
    import numpy as np
    from scipy.optimize import minimize
    S=SHELL_SCALE
    xs=np.asarray([np.linspace(float(a),float(b),97) for a,b in box])
    u=np.exp(3*(1-np.sqrt(xs)))
    energy=u*(u-2)
    tau=np.sqrt(xs)*u*(u-1)
    require(len(box)==comb(size,2),"incomplete distance template")
    matrices=shell_edge_matrices(size)
    def objective(z):
        c,t,h=z[:-2],z[-2],z[-1]
        eig,V=np.linalg.eigh(np.einsum("i,ijk->jk",c,matrices))
        tail=eig[:-D]
        vec=V[:,:-D]
        distance=2*(tail@tail+sum(tail)**2/(D+1))
        derivative=4*np.einsum("k,ik->i",tail+sum(tail)/(D+1),
                                np.einsum("ak,iab,bk->ik",vec,matrices,vec))
        differences=xs-c[:,None]
        values=energy+h*tau-t*differences**2
        idx=(np.arange(len(box)),values.argmin(axis=1))
        dx=differences[idx]
        return -(t*distance+sum(values[idx])),-np.r_[t*(derivative+2*dx),distance-dx@dx,sum(tau[idx])]
    start=np.r_[np.where(xs[:,0]>=2,xs[:,0],1.),0.55,-0.2 if stationary else 0.]
    result=minimize(objective,start,jac=True,method="L-BFGS-B",
                    bounds=[(-2,8)]*len(box)+[(0,8),(-3,3) if stationary else (0,0)],options={"maxiter":100,"ftol":1.e-12})
    values=np.rint(result.x*S).astype(int).tolist()
    centers=values[:-2]
    eig=np.linalg.eigvalsh(np.einsum("i,ijk->jk",centers,matrices))
    lower=(np.floor(eig[:-D]*2*size).astype(int)-1).tolist()
    return [centers,*values[-2:],lower],-result.fun


def propose_shifted_shell_rank(box):
    """Optimize the scalar minima in epigraph form, adding violated samples."""
    import numpy as np
    from scipy.optimize import minimize
    S=SHELL_SCALE
    pairs=np.asarray(census.edges(N))
    i,j=pairs.T
    xs=np.array([np.linspace(float(a),float(b),193) for a,b in box])
    u=np.exp(3*(1-np.sqrt(xs)))
    E=u*(u-2)
    tau=np.sqrt(xs)*u*(u-1)
    m=EDGE_COUNT
    matrices=shell_edge_matrices()
    start,_=propose_shell_rank(box)
    c,t,h=np.array(start[0])/S,max(start[1]/S,.02),start[2]/S
    # Variables are t*c, t*z, t, h, and the scalar hypographs. All
    # constraints on scalar samples are affine in these variables.
    z=np.r_[t*c,np.zeros(N-1),t,h,(E+h*tau-t*xs**2+2*t*c[:,None]*xs).min(axis=1)]
    def geometry(x):
        t=x[m+N-1]
        c=x[:m]/t
        shift=np.r_[x[m:m+N-1],-sum(x[m:m+N-1])]/t
        eig,V=np.linalg.eigh(np.einsum("i,ijk->jk",c+shift[i]+shift[j],matrices))
        tail=eig[:-D]
        vec=V[:,:-D]
        f=2*(tail@tail+sum(tail)**2/(D+1)-shift@shift)-c@c
        der=4*np.einsum("k,ik->i",tail+sum(tail)/(D+1),
                        np.einsum("ak,iab,bk->ik",vec,matrices,vec))
        dc=der-2*c
        dz=np.bincount(i,der,minlength=N)+np.bincount(j,der,minlength=N)-4*shift
        return -(t*f+sum(x[-m:])), -np.r_[dc,dz[:-1]-dz[-1],f-dc@c-dz@shift,0,np.ones(m)]
    active={(e,k) for e in range(m) for k in (0,48,96,144,192)}
    for _ in range(14):
        edges,ks=np.asarray(sorted(active)).T
        q=xs[edges,ks]
        A=np.zeros((len(edges),len(z)))
        idx=np.arange(len(edges))
        A[idx,edges]=2*q
        A[:,m+N-1]=-q*q
        A[:,m+N]=tau[edges,ks]
        A[idx,len(z)-m+edges]=-1.
        rhs=E[edges,ks]
        res=minimize(geometry,z,jac=True,method="SLSQP",
                     bounds=[(-32,32)]*(m+N-1)+[(.005,8),(-4,4)]+[(None,None)]*m,
                     constraints=[dict(type="ineq",fun=lambda x:A@x+rhs,jac=lambda x:A)],
                     options={"ftol":1e-9,"maxiter":90})
        z=res.x
        vals=E+z[m+N]*tau-z[m+N-1]*xs**2+2*z[:m,None]*xs
        new={(e,int(k)) for e,k in enumerate(vals.argmin(axis=1)) if vals[e,k]<z[-m+e]-1.e-7}
        if not new-active:
            break
        active.update(new)
    t=z[m+N-1]
    centers=np.rint(z[:m]*S/t).astype(int)
    shifts=np.rint(z[m:m+N-1]*S/t).astype(int)
    shifts=np.r_[shifts,-shifts.sum()]
    eig=np.linalg.eigvalsh(np.einsum("i,ijk->jk",centers+shifts[i]+shifts[j],matrices))
    lower=(np.floor(eig[:-D]*2*N).astype(int)-1).tolist()
    proof=[centers.tolist(),round(t*S),round(z[m+N]*S),lower,shifts.tolist()]
    return proof,-geometry(z)[0]+sum(vals.min(axis=1)-z[-m:])


def colored_rank_polynomial(box,cut):
    """A nonnegative squared-distance polynomial on a labeled Euclidean clique."""
    vertices,centers,brackets,*extra=cut
    require(len(extra)<=1,"unexpected rank localizer fields")
    masses=extra[0] if extra else [1]*len(vertices)
    require(vertices==sorted(set(vertices)) and all(type(v) is int and 0<=v<N for v in vertices),
            "invalid rank localizer clique")
    distance=shell_rank_distance(centers,brackets,len(vertices),masses)
    normal=max(masses)**2
    poly=Counter({0:-distance/normal})
    for pair,(a,b),c in zip(combinations(vertices,2),combinations(masses,2),centers,strict=True):
        e=census.edges(N).index(pair)
        lo,hi=box[e]
        shift=lo-F(c,SHELL_SCALE)
        code=moment_code((e,))
        factor=F(a*b,normal)
        poly[0]+=factor*shift**2
        poly[code]+=factor*2*shift*(hi-lo)
        poly[2*code]+=factor*(hi-lo)**2
    return dict(poly)


def colored_rank_cuts(cell):
    import numpy as np
    initial,_=propose_shell_rank(cell)
    means=np.array([min(max(1.,float(a)),float(b)) for a,b in cell])
    variance=np.zeros(EDGE_COUNT)
    cuts=[[list(range(N)),initial[0],initial[3]],*shell_subset_cuts(means,variance,3)]
    weighted=weighted_shell_cut(means,variance)
    return cuts if weighted is None else [*cuts,weighted]


def shell_sdp_row(model,vertices,centers,lower,masses=None):
    require(model.instance.n==N and model.instance.d==D and vertices==sorted(set(vertices))
            and all(type(i) is int and 0<=i<N for i in vertices),"invalid shell rank subset")
    masses=[1]*len(vertices) if masses is None else masses
    distance=shell_rank_distance(centers,lower,len(vertices),masses)
    normal=max(masses)**2
    terms={}
    diag=sdp._lift_indices(EDGE_COUNT)
    rhs=-distance/normal
    for pair,(a,b),c in zip(combinations(vertices,2),combinations(masses,2),centers,strict=True):
        e=census.edges(N).index(pair)
        factor=F(a*b,normal)
        center=F(c,SHELL_SCALE)
        terms[model.variables["W"][diag[e,e]]]=-factor
        terms[model.variables["s"][e]]=2*factor*center
        rhs+=factor*center**2
    return base.ExactRow(terms,rhs,"shell_rank_distance")


def shell_sdp_cuts(model,primal,limit=12):
    import numpy as np
    columns=model.variables
    means=np.array([primal[j] for j in columns["s"]])
    diag=sdp._lift_indices(EDGE_COUNT)
    var=np.array([primal[columns["W"][diag[e,e]]] for e in range(EDGE_COUNT)])-means**2
    cuts=shell_subset_cuts(means,var,limit)
    weighted=weighted_shell_cut(means,var)
    return cuts if weighted is None else [*cuts,weighted]


def tetra_gram(q):
    # Edges are ordered 01,02,03,12,13,23. Use vertex 3 as origin.
    return ((q[2],(q[2]+q[4]-q[0])/2,(q[2]+q[5]-q[1])/2),
            ((q[2]+q[4]-q[0])/2,q[4],(q[4]+q[5]-q[3])/2),
            ((q[2]+q[5]-q[1])/2,(q[4]+q[5]-q[3])/2,q[5]))


@lru_cache(maxsize=1)
def tetra_corners():
    # The sign of the coefficient of q_ij in a centered Rayleigh form is
    # -sign(v_i v_j). One of these eight corners minimizes every fixed form.
    return tuple(tuple(int(((s>>i)&1)==((s>>j)&1)) for i,j in combinations(range(4),2)) for s in range(8))


def propose_tetra_frames(box):
    import numpy as np
    ids={e:i for i,e in enumerate(census.edges(N))}
    choices=[]
    for vs in combinations(range(N),4):
        cell=np.array([box[ids[e]] for e in combinations(vs,2)],dtype=float)
        center=np.rint(cell.mean(axis=1)*4096).astype(int)
        middle=np.asarray(tetra_gram(center/4096))
        try:
            transform=np.linalg.inv(np.linalg.cholesky(middle))
        except np.linalg.LinAlgError:
            continue
        corners=np.array([tetra_gram(cell[np.arange(6),side]) for side in tetra_corners()])
        lower=np.linalg.eigvalsh(transform@corners@transform.T).min()
        weight=min(4096,int(np.floor(4096*lower))-1)
        if weight>0:
            corners=np.array([tetra_gram(cell[np.arange(6),1-np.asarray(side)]) for side in tetra_corners()])
            upper=int(np.ceil(4096*np.linalg.eigvalsh(transform@corners@transform.T).max()))+1
            choices.append((weight,list(vs),center.tolist(),upper))
    return [[vs,center,v] for w,vs,center,upper in sorted(choices,reverse=True)[:2] for v in (w,-upper)]


def candidate_axis_frames(box):
    """Bound the two opposite pair axes and the line between their midpoints separately."""
    import numpy as np
    pairs=census.edges(N)
    vertices=[0,1,2,3]
    axes=np.array([[-1,1,0],[0,0,-1],[-1,-1,1]],dtype=float)
    inverse=np.linalg.inv(axes)
    # In these axes the off-diagonal entries depend only on differences
    # of the four long distances of the candidate K(2,2).
    cells=[box[pairs.index(p)] for p in combinations(vertices,2)]
    corners=np.asarray([axes@np.asarray(tetra_gram(q),dtype=float)@axes.T for q in product(*cells)])
    lo,hi=corners.min(axis=0),corners.max(axis=0)
    mid=(lo+hi)/2
    radius=((hi-lo)/2).sum(axis=1)
    frames=[]
    for sign in (1,-1):
        G=inverse@(mid-sign*np.diag(radius+1/256))@inverse.T
        if np.linalg.eigvalsh(G)[0]<1/512:
            continue
        d=G.diagonal()
        q=[d[0]+d[1]-2*G[0,1],d[0]+d[2]-2*G[0,2],d[0],d[1]+d[2]-2*G[1,2],d[1],d[2]]
        centers=np.rint(np.asarray(q)*4096).astype(int).tolist()
        proposed=np.asarray(tetra_gram(np.asarray(centers)/4096))
        if all(np.linalg.eigvalsh(sign*(np.asarray(tetra_gram(q),dtype=float)-proposed))[0]>1.e-7 for q in product(*cells)):
            frames.append([vertices,centers,sign*4096])
    return frames


def tetra_frame_cone(model,vertices,centers,weight):
    require(model.instance.d==3 and model.instance.n==N and len(vertices)==4 and vertices==sorted(set(vertices))
            and all(type(v) is int and 0<=v<N for v in vertices) and len(centers)==6
            and all(type(v) is int for v in centers) and type(weight) is int and weight!=0,
            "invalid tetrahedral frame")
    pairs=census.edges(N)
    cell=[model.box[pairs.index(e)] for e in combinations(vertices,2)]
    middle=tetra_gram([F(c,4096) for c in centers])
    sign=1 if weight>0 else -1
    t=F(abs(weight),4096)
    def adjugate(m):
        (a,b,c),(_,d,e),(_,_,f)=m
        return ((d*f-e*e,c*e-b*f,b*e-c*d),(c*e-b*f,a*f-c*c,b*c-a*e),
                (b*e-c*d,b*c-a*e,a*d-b*b))
    def determinant(m,adj):
        return sum(u*v for u,v in zip(m[0],adj[0],strict=True))
    def positive(m):
        adj=adjugate(m)
        return m[0][0]>0 and adj[2][2]>0 and determinant(m,adj)>0
    require(positive(middle),"singular tetrahedral reference form")
    for side in tetra_corners():
        gram=tetra_gram([b[k if sign>0 else 1-k] for b,k in zip(cell,side,strict=True)])
        require(positive(tuple(tuple(sign*(x-t*y) for x,y in zip(r,s,strict=True))
                               for r,s in zip(gram,middle,strict=True))),"unverified frame eigenvalue")
    # If F contains the three physical frame columns, F^T F >= t M > 0.
    # In dimension three this implies F adj(M) F^T >= t det(M) I.
    # The corresponding upper bound follows from F^T F <= t M.
    # Evaluate that form on all vertex differences, using q and q*q.
    adj=adjugate(middle)
    det=determinant(middle,adj)
    def product(i,j,k,l):
        terms=Counter()
        for a,b,sign in ((i,l,1),(j,k,1),(i,k,-1),(j,l,-1)):
            if a!=b:
                terms[pairs.index(tuple(sorted((a,b))))]+=F(sign,2)
        return terms
    projections=[[product(i,N-1,a,vertices[-1]) for a in vertices[:3]] for i in range(N-1)]
    lift=sdp._lift_indices(EDGE_COUNT)
    entries=[]
    for i,j in combinations_with_replacement(range(N-1),2):
        terms=Counter({model.variables["s"][e]:-t*det*v for e,v in product(i,N-1,j,N-1).items()})
        for a,left in enumerate(projections[i]):
            for b,right in enumerate(projections[j]):
                for e,u in left.items():
                    for f,v in right.items():
                        terms[model.variables["W"][lift[min(e,f),max(e,f)]]]+=adj[a][b]*u*v
        entries.append(sdp._row((k,sign*v) for k,v in terms.items()))
    return sdp.PSDConeSpec("compression",N-1,tuple(entries))


def with_tetra_frames(model,frames):
    return replace(model,psd_cones=(*model.psd_cones,*(tetra_frame_cone(model,*row) for row in frames)))


def shell_subset_cuts(means,var,limit):
    import numpy as np
    from scipy.optimize import minimize
    candidates=[]
    for n in range(D+2,N+1):
        mats=shell_edge_matrices(n)
        for vertices in combinations(range(N),n):
            edges=[census.edges(N).index(p) for p in combinations(vertices,2)]
            q=means[edges]
            def gap(c):
                eig,V=np.linalg.eigh(np.einsum("i,ijk->jk",c,mats))
                tail=eig[:-D]
                vec=V[:,:-D]
                distance=2*(tail@tail+sum(tail)**2/(D+1))
                derivative=4*np.einsum("k,ik->i",tail+sum(tail)/(D+1),
                                        np.einsum("ak,iab,bk->ik",vec,mats,vec))
                return np.sum((q-c)**2)-distance,2*(c-q)-derivative
            opt=minimize(gap,q,jac=True,method="L-BFGS-B",
                         bounds=[(-12,12)]*len(q),options={"maxiter":24})
            violation=-opt.fun-sum(var[edges])
            if violation<=1.e-5:
                continue
            centers=np.rint(SHELL_SCALE*opt.x).astype(int).tolist()
            eig=np.linalg.eigvalsh(np.einsum("i,ijk->jk",centers,mats))
            lower=(np.floor(eig[:-D]*2*n).astype(int)-1).tolist()
            candidates.append((violation/len(edges),[list(vertices),centers,lower]))
    return [cut for _,cut in sorted(candidates,reverse=True)[:limit]]


def weighted_shell_cut(means,variance):
    """Separate a rank inequality in a distance norm with fitted vertex masses."""
    import numpy as np
    from scipy.optimize import minimize
    i,j=np.asarray(census.edges(N)).T
    def spectrum(c,w):
        Dmat=np.zeros((N,N))
        Dmat[i,j]=Dmat[j,i]=c
        p=w/w.sum()
        center=Dmat@p
        roots=np.sqrt(w)
        gram=-.5*np.outer(roots,roots)*(Dmat-center[:,None]-center[None,:]+p@center)
        # Move the translation eigenvalue above the physical spectrum.
        return np.linalg.eigh(gram+1024*np.outer(roots,roots)/w.sum())
    def objective(z):
        c,w=z[:EDGE_COUNT],z[EDGE_COUNT:]
        eig,V=spectrum(c,w)
        tail=eig[:N-1-D]
        V=V[:,:N-1-D]
        coeff=tail+tail.sum()/(D+1)
        factor=w[i]*w[j]
        cost=(c-means)**2+variance
        gap=factor@cost-2*(tail@tail+tail.sum()**2/(D+1))
        dc=2*factor*(c-means)+4*np.sqrt(factor)*((V[i]*V[j])@coeff)
        # Changes in the centering origin vanish on centered eigenvectors.
        dw=np.bincount(i,w[j]*cost,minlength=N)+np.bincount(j,w[i]*cost,minlength=N)
        dw-=4*(V**2@(coeff*tail))/w
        mass=factor.sum()
        return gap/mass,np.r_[dc,dw-(gap/mass)*(w.sum()-w)]/mass
    result=minimize(objective,np.r_[means,np.ones(N)],jac=True,method="L-BFGS-B",
                    bounds=[(-12,12)]*EDGE_COUNT+[(.125,1.)]*N,options={"maxiter":55})
    if result.fun>=-1.e-5:
        return None
    c=np.rint(result.x[:EDGE_COUNT]*SHELL_SCALE).astype(int)
    w=np.rint(result.x[EDGE_COUNT:]*32).astype(int)
    eig,_=spectrum(c/SHELL_SCALE,w/w.max())
    lower=np.floor(eig[:N-1-D]*w.max()*2*w.sum()*SHELL_SCALE).astype(int)-1
    return [list(range(N)),c.tolist(),lower.tolist(),w.tolist()]


def shell_bundle_floor(box,proof):
    """Add nonnegative rank inequalities on overlapping vertex subsets before scalar minimization."""
    h,rows=proof
    require(type(h) is int,"invalid bundle virial")
    quadratic=[[0,0,0] for _ in box]
    offset=F(0)
    for weight,(vertices,centers,lower) in rows:
        require(type(weight) is int and weight>0 and vertices==sorted(set(vertices)) and
                all(type(i) is int and 0<=i<N for i in vertices),"invalid shell bundle row")
        offset+=F(weight,SHELL_SCALE)*shell_rank_distance(centers,lower,len(vertices))
        for pair,c in zip(combinations(vertices,2),centers,strict=True):
            entry=quadratic[census.edges(N).index(pair)]
            entry[0]+=weight
            entry[1]+=weight*c
            entry[2]+=weight*c*c
    return offset+sum(shell_quadratic_floor((a*SHELL_SCALE).__floor__(),(b*SHELL_SCALE).__ceil__(),*q,h)
                      for (a,b),q in zip(box,quadratic,strict=True))


def radial_envelope_domain(inst,mask,cell,physical,*,candidate=False,labeled=False):
    if candidate:
        root=candidate_reference()[0]
        require(inst==root.instance and mask==physical==root.weak_mask,"different ordered rank envelope")
        order=root.order
    else:
        # A fixed descendant cannot be relabeled without rechecking all
        # inherited inequalities. A labeled LP makes no additional order claim.
        order=() if labeled else shell_cell_order(mask,cell)
    bounds=with_seven_floors(table_bounds(),selected_seven_floors(physical))
    box=fragment_exclusion_support(inst,physical,cell,order,rank=True,prior=LOWER,
                                   short_cut=inst.r_min,radon=True,fragment_bounds=bounds)
    fragments=[(edges,bounds[size,code]) for size,code,edges in induced(N,physical,SIZES)]
    return box,order,fragments


def radial_profile_rows(inst,mask,physical,box):
    """On each labeled domain, retain the full univariate residual of the parent dual."""
    sources={}
    names=[f"{physical}.moment_floor.json.gz"]
    if not physical and mask:
        names.append(f"shell_histogram_{mask}")
    for name in names:
        if name.startswith("shell_histogram_"):
            if read_json(ARCHIVES/"long_pair_counts.json.gz")["rows"][mask.bit_count()]["kind"]!="moment":
                continue
        elif not (ARCHIVES/name).is_file():
            continue
        floor,terms=native_profile(inst,physical,name)
        sources[name]=floor,terms
    for index,(_,code,edges) in enumerate(induced(N,physical,(7,))):
        if str(code) not in proved_fragment_profiles():
            continue
        label,image=fragment_profile_embedding(physical,edges)
        require(label==code,"fragment profile graph mismatch")
        floor,costs=fragment_marginals(inst,code)
        terms={}
        for e,j in zip(edges,image,strict=True):
            domain,p,w,t,minimum,n=costs[j]
            terms[e]=domain,tuple(v/n for v in p),F(w)/n,t/n,minimum/n
        sources[f"deletion_{index}"]=floor,terms
    rows={}
    for name,(floor,terms) in sources.items():
        if all(domain[0]<=box[e][0]<box[e][1]<=domain[1] for e,(domain,*_) in terms.items()):
            # sum[(w-1)V + t*tau - P] <= sum(minima) - floor.
            rhs=sum(term[-1] for term in terms.values())-floor
            rows[name]=rhs,{e:(w-1,t,subinterval_polynomial(p,domain,box[e]))
                            for e,(domain,p,w,t,minimum) in terms.items()}
    return rows


@lru_cache(maxsize=1)
def proved_fragment_profiles():
    return frozenset(k for k,v in read_json(ARCHIVES/"seven_moment_fragments.json.gz")["fragments"].items()
                     if "proof" in v)


def radial_envelope_floor(box,order,fragments,proof,domain):
    scale=1<<24
    h,rows=proof
    require(type(h) is int,"invalid radial virial multiplier")
    energy=[F(1)]*EDGE_COUNT
    virial=[F(h,scale)]*EDGE_COUNT
    profiles=radial_profile_rows(*domain,box) if any(kind=="profile" for _,kind,_ in rows) else {}
    local_poly=[Counter() for _ in box]
    poly=[[F(0),F(0),F(0)] for _ in box]
    constant=F(0)
    for w,kind,data in rows:
        require(type(w) is int and w>0,"invalid radial multiplier")
        weight=F(w,scale)
        if kind=="fragment":
            require(type(data) is int and 0<=data<len(fragments),"invalid fragment index")
            edges,floor=fragments[data]
            constant+=weight*floor
            for e in edges:
                energy[e]-=weight
        elif kind=="profile":
            require(data in profiles,"profile is outside its labeled radial domain")
            rhs,terms=profiles[data]
            constant-=weight*rhs
            for e,(m,t,p) in terms.items():
                energy[e]+=weight*m
                virial[e]+=weight*t
                for j,c in enumerate(p):
                    local_poly[e][j]+=weight*c
        elif kind=="order":
            require(type(data) is int and 0<=data<len(order),"invalid radial order index")
            e,f=order[data]
            poly[e][1]+=weight
            poly[f][1]-=weight
        elif kind=="gram":
            require(len(data)==N and all(type(v) is int for v in data) and sum(data)==0,"invalid Gram direction")
            for e,(a,b) in enumerate(census.edges(N)):
                poly[e][1]-=weight*data[a]*data[b]/4096**2
        else:
            require(kind in ("rank","weighted_rank"),"unknown radial envelope row")
            vs,c,bounds,*extra=data
            require(len(extra)==int(kind=="weighted_rank"),"invalid radial rank masses")
            masses=extra[0] if extra else [1]*len(vs)
            require(vs==sorted(set(vs)) and all(type(v) is int and 0<=v<N for v in vs),"invalid rank clique")
            constant+=weight*shell_rank_distance(c,bounds,len(vs),masses)
            for pair,(a,b),v in zip(combinations(vs,2),combinations(masses,2),c,strict=True):
                e=census.edges(N).index(pair)
                center=F(v,SHELL_SCALE)
                t=weight*a*b
                poly[e][0]+=t*center**2
                poly[e][1]-=2*t*center
                poly[e][2]+=t
    total=constant
    for (a,b),(k,l,t),w,v,local in zip(box,poly,energy,virial,local_poly,strict=True):
        require(a<b,"degenerate radial envelope interval")
        normalized=(k+a*l+t*a*a,(b-a)*(l+2*t*a),t*(b-a)**2)
        polynomial=[local[j]+(normalized[j] if j<3 else 0) for j in range(max(2,max(local,default=0))+1)]
        total+=marginal_floor(a,b,polynomial,w,v)
    return total


def propose_radial_envelope(inst,mask,cell,physical,*,candidate=False,profiles=False,labeled=False,exact_floor=None):
    """Separate clique rank, centered Gram and deletion inequalities on the same pair marginals."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import block_diag,csr_matrix,vstack
    from scipy.linalg import helmert
    box,order,fragments=radial_envelope_domain(inst,mask,cell,physical,candidate=candidate,labeled=labeled)
    if box is None:
        return {"empty":True}
    if any(a==b for a,b in box):
        return None
    q=np.array([np.linspace(float(a),float(b),65) for a,b in box])
    u=np.exp(3*(1-np.sqrt(q)))
    energy=u*(u-2)
    tau=np.sqrt(q)*u*(u-1)
    eq=vstack([block_diag([csr_matrix(np.ones((1,q.shape[1]))) for _ in box]),csr_matrix(tau.ravel())])
    A,rhs,labels=[],[],[]
    def add(arr,b,kind,data):
        A.append(csr_matrix(arr.ravel()))
        rhs.append(float(b))
        labels.append((kind,data))
    for i,(edges,floor) in enumerate(fragments):
        arr=np.zeros_like(q)
        arr[list(edges)]=-energy[list(edges)]
        add(arr,-floor,"fragment",i)
    if profiles:
        x=np.linspace(0.,1.,q.shape[1])
        for name,(b,terms) in radial_profile_rows(inst,mask,physical,box).items():
            arr=np.zeros_like(q)
            for e,(m,t,p) in terms.items():
                arr[e]=float(m)*energy[e]+float(t)*tau[e]-np.polynomial.polynomial.polyval(x,list(map(float,p)))
            add(arr,b,"profile",name)
    for i,(e,f) in enumerate(order):
        arr=np.zeros_like(q)
        arr[e],arr[f]=-q[e],q[f]
        add(arr,0,"order",i)
    rank,estimate=propose_shell_rank(box)
    pending=[[list(range(N)),rank[0],rank[3]]]
    H=helmert(N)
    seen=set()
    scale=1<<24
    for iteration in range(10):
        for cut in pending:
            vs,c,bounds,*extra=cut
            masses=extra[0] if extra else [1]*len(vs)
            key=tuple(vs),tuple(c),tuple(masses)
            if key in seen:
                continue
            seen.add(key)
            edges=[census.edges(N).index(pair) for pair in combinations(vs,2)]
            arr=np.zeros_like(q)
            factors=np.array([a*b for a,b in combinations(masses,2)])
            arr[edges]=-factors[:,None]*(q[edges]-np.asarray(c)[:,None]/SHELL_SCALE)**2
            add(arr,-shell_rank_distance(c,bounds,len(vs),masses),"weighted_rank" if extra else "rank",cut)
        result=linprog(energy.ravel(),A_eq=eq,b_eq=np.r_[np.ones(EDGE_COUNT),0.],
                       A_ub=vstack(A),b_ub=rhs,method="highs",options={"threads":1,"parallel":False})
        if not result.success:
            return None
        if result.fun>float(UPPER):
            proof=[round(-result.eqlin.marginals[-1]*scale),
                   [[w,kind,data] for z,(kind,data) in zip(result.ineqlin.marginals,labels,strict=True)
                    if (w:=round(-z*scale))>0]]
            value=radial_envelope_floor(box,order,fragments,proof,(inst,mask,physical))
            if value>UPPER:
                if exact_floor is not None:
                    exact_floor.append(value)
                return {"dual":proof}
        mass=result.x.reshape(q.shape)
        means=(mass*q).sum(axis=1)
        var=(mass*(q-means[:,None])**2).sum(axis=1)
        pending=shell_subset_cuts(means,var,8)
        if profiles:
            weighted=weighted_shell_cut(means,var)
            if weighted is not None:
                pending.append(weighted)
        M=np.zeros((N,N))
        for (i,j),x in zip(census.edges(N),means,strict=True):
            M[i,j]=M[j,i]=x
        eig,V=np.linalg.eigh(-H@M@H.T/2)
        added=False
        for k in np.flatnonzero(eig<-.00001):
            v=np.rint(4096*(H.T@V[:,k])).astype(int).tolist()
            v[-1]=-sum(v[:-1])
            key=tuple(v)
            if key not in seen:
                seen.add(key)
                a=[v[i]*v[j]/4096**2 for i,j in census.edges(N)]
                add(q*np.asarray(a)[:,None],0,"gram",v)
                added=True
        if not pending and not added:
            break
    print(f"rank envelope mask={mask} physical={physical} sampled_floor={result.fun:.8f}",flush=True)
    return None


def propose_shell_bundle(box,initial):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix,block_diag,vstack
    samples=49
    xs=np.array([np.linspace(float(a),float(b),samples) for a,b in box])
    u=np.exp(3*(1-np.sqrt(xs)))
    objective=(u*(u-2)).ravel()
    tau=(np.sqrt(xs)*u*(u-1)).ravel()
    mass_row=csr_matrix(np.ones((1,samples)))
    equalities=vstack([block_diag([mass_row]*EDGE_COUNT),csr_matrix(tau)])
    eq_rhs=np.r_[np.ones(EDGE_COUNT),0.]
    centers,_,_,lower=initial
    cuts=[]
    inequalities=[]
    rhs=[]
    pending=[[list(range(N)),centers,lower]]
    best=None
    for _ in range(6):
        for vertices,c,lo in pending:
            if [vertices,c,lo] in cuts:
                continue
            inds=[census.edges(N).index(p) for p in combinations(vertices,2)]
            row=np.zeros_like(xs)
            row[inds]=-((xs[inds]-np.asarray(c)[:,None]/SHELL_SCALE)**2)
            inequalities.append(csr_matrix(row.ravel()))
            rhs.append(-float(shell_rank_distance(c,lo,len(vertices))))
            cuts.append([vertices,c,lo])
        result=linprog(objective,A_eq=equalities,b_eq=eq_rhs,A_ub=vstack(inequalities),b_ub=rhs,
                       method="highs",options={"threads":1,"parallel":False})
        if not result.success:
            break
        weights=np.rint(-result.ineqlin.marginals*SHELL_SCALE).astype(int).tolist()
        proof=[round(-result.eqlin.marginals[-1]*SHELL_SCALE),
               [[w,cut] for w,cut in zip(weights,cuts,strict=True) if w>0]]
        if best is None or result.fun>best[0]:
            best=result.fun,proof
        if result.fun>float(UPPER)+0.004 and shell_bundle_floor(box,proof)>UPPER:
            return proof
        masses=result.x.reshape(xs.shape)
        means=(masses*xs).sum(axis=1)
        var=(masses*(xs-means[:,None])**2).sum(axis=1)
        pending=shell_subset_cuts(means,var,20)
        if not pending:
            break
    if best is not None and best[0]>float(UPPER) and shell_bundle_floor(box,best[1])>UPPER:
        return best[1]
    return None


def shell_rank_split(box, proof):
    import numpy as np
    centers,t,h,_=proof
    c=np.array(centers)/SHELL_SCALE
    eig,V=np.linalg.eigh(np.einsum("i,ijk->jk",c,shell_edge_matrices()))
    tail=eig[:-D]
    deriv=4*np.einsum("k,ik->i",tail+sum(tail)/(D+1),
                       np.einsum("ak,iab,bk->ik",V[:,:-D],shell_edge_matrices(),V[:,:-D]))
    means=c-deriv/2
    best=None
    for e,(a,b) in enumerate(box):
        xs=np.linspace(float(a),float(b),65)
        u=np.exp(3*(1-np.sqrt(xs)))
        phi=u*(u-2)+h/SHELL_SCALE*np.sqrt(xs)*u*(u-1)-t/SHELL_SCALE*(xs-c[e])**2
        # A marginal relaxed between two separated wells can be sharpened
        # on either branch. Favor wells straddling the requested mean.
        left=np.minimum.accumulate(phi)
        right=np.minimum.accumulate(phi[::-1])[::-1]
        span=np.maximum(0,np.minimum(means[e]-xs[0],xs[-1]-means[e]))
        for j in range(8,57):
            cut=F(round(xs[j]*SHELL_SCALE),SHELL_SCALE)
            if not a<cut<b:
                continue
            score=(max(0,phi[j]-max(left[j],right[j]))*span
                   +0.015*float(b-a)*(1-abs(j-32)/40))
            if best is None or score>best[0]:
                best=score,e,cut
    require(best is not None,"shell rank split grid exhausted")
    return best[1:]


def shell_rank_tree(mask,box,budget,checkpoint,bundle=False):
    nodes=read_json(checkpoint) if checkpoint.exists() else {}
    made=0
    def visit(cell,i):
        nonlocal made
        key=str(i)
        if key not in nodes:
            if made>=budget:
                return None
            made+=1
            proof,estimate=propose_shell_rank(cell)
            row=None
            if estimate>float(UPPER) and shell_rank_floor(cell,proof)>UPPER:
                row={"rank":proof}
            elif bundle:
                combined=propose_shell_bundle(cell,proof)
                if combined is not None:
                    row={"bundle":combined}
            if row is None:
                edge,cut=shell_rank_split(cell,proof)
                row={"split":[edge,str(cut)]}
            nodes[key]=row
        row=nodes[key]
        if "split" not in row:
            return row
        branches=[]
        for j,child in enumerate(partition_children(mask,cell,dict(row,orbit_maximum=True),"colored",0)):
            branch=visit(child,2*i+1+j)
            if branch is None:
                return None
            branches.append(branch)
        return {"split":row["split"],"children":branches}
    tree=visit(box,0)
    if tree is None and made:
        write_json(checkpoint,nodes)
    return tree,made


def cell_actions(mask,box):
    colors={interval:i for i,interval in enumerate(sorted(set(box)))}
    labels=tuple(colors[interval] for interval in box)
    return [p for p in loc._graph_actions(N,mask) if all(labels[e]==labels[f] for e,f in enumerate(p))]


def ordered_cell_actions(group,order):
    if not order:
        return group
    pairs=set(order)
    return [p for p in group if all((p[e],p[f]) in pairs for e,f in order)]


def child_maximum_orders(mask,box,row,order):
    if "orbit_maximum" not in row:
        return order,order
    edge=row["split"][0]
    group=cell_actions(mask,box)
    orbit={p[edge] for p in group}
    # On the right we may put an orbit maximum at the split edge. Retain
    # earlier inequalities only if their stabilizer realizes the same orbit.
    compatible={p[edge] for p in ordered_cell_actions(group,order)}==orbit
    right=set(order) if compatible else set()
    right.update((edge,f) for f in orbit if f!=edge)
    return order,tuple(sorted(right))


def shell_cell_order(mask,box,inherited=()):
    group=ordered_cell_actions(cell_actions(mask,box),inherited)
    order=list(inherited)
    for e in range(EDGE_COUNT):
        order.extend((e,f) for f in sorted({p[e] for p in group}-{e}))
        group=[p for p in group if p[e]==e]
    return tuple(dict.fromkeys(order))


def shell_force_model(inst,mask,box,physical=0,inherited_order=(),*,fixed_order=None):
    from run_morse7_rho3 import with_force_residuals
    order=shell_cell_order(mask,box,inherited_order) if fixed_order is None else fixed_order
    require(physical in (0,mask),"incompatible physical and partition graphs")
    bounds=with_seven_floors(table_bounds(),selected_seven_floors(physical))
    if physical:
        extents=ARCHIVES/f"{physical}.extrema.json.gz"
        history=read_json(extents) if extents.is_file() else []
        if history:
            bounds_box=history[-1]["box"]
            if bounds_box is None:
                return None
            box=tuple((max(a,F(c)),min(b,F(d))) for (a,b),(c,d) in zip(box,bounds_box,strict=True))
            if any(a>b for a,b in box):
                return None
    box=fragment_exclusion_support(inst,physical,box,order,rank=True,prior=LOWER,short_cut=inst.r_min,
                                   radon=True,fragment_bounds=bounds)
    if box is None:
        return None
    model=curved_exclusion_model(inst,physical,box,(),(),LOWER,integrated_pairs=True,fragment_bounds=bounds)
    # The cell stabilizer supplies the order. Attach its inequalities
    # explicitly even when its symmetry differs from the physical mask.
    order_rows=tuple(row for row in sdp._geometry_rows(replace(model,order=order),True)
                     if row.tag in ("order","order_RLT"))
    model=replace(model,inequalities=(*model.inequalities,*order_rows))
    model=with_force_residuals(model)
    return replace(model,psd_cones=(*model.psd_cones,area_cone(model.variables["W"])))


def shell_force_root(inst,mask,box,seconds,*,split=False,physical=0,profiles=False,inherited_order=(),carry=False,
                     moment_leaf=None):
    model=shell_force_model(inst,mask,box,physical,inherited_order)
    if model is None:
        return {"empty":True}
    cuts={"pair":[[e,*row] for e,(a,b) in enumerate(colored_support(model.box))
                  for row in candidate_pair_quadratics(a,b)],"rank":[],"lift":[]}
    frames=propose_tetra_frames(model.box)
    if frames:
        cuts["tetra_frames"]=frames
    if physical and (ARCHIVES/f"{physical}.moment_floor.json.gz").is_file():
        name=f"{physical}.moment_floor.json.gz"
        _,params=with_native_profile(model,name)
        cuts["profile"]=[name,params]
    if profiles and physical:
        cuts["fragment_costs"]=True
        cuts["fragment_profiles"]="quadratic_chord"
    if profiles and not physical:
        name=f"shell_histogram_{mask}"
        _,params=with_native_profile(model,name)
        cuts["profile"]=[name,params]
    if "profile" in cuts:
        cuts["profile_groups"]=[[]]
    for iteration in range(2):
        tightened=candidate_cut_model(model,cuts)
        result=sdp.solve(tightened,seconds=seconds,ceiling=UPPER)
        proof=result.certificate
        lower=result.lower
        if proof and not proof["farkas"] and lower<=UPPER:
            lower,coeff=curve_dual(tightened,proof)
            if lower>UPPER:
                return {"cuts":cuts,"dual":proof,"curve_coefficients":coeff}
        if proof and (proof["farkas"] or lower>UPPER):
            return {"cuts":cuts,"dual":proof}
        print(f"shell force mask={mask} round={iteration} lower={float(lower) if proof else None}",flush=True)
        if iteration==0 and result.primal is not None:
            if "profile" in cuts:
                selected=[]
                with_native_profile(model,*cuts["profile"],separate=(result.primal,selected))
                if selected:
                    cuts["profile_groups"].append(selected)
            cuts.update(rank=list(sdp.spectral_cuts(model,result.primal)),shell_rank=shell_sdp_cuts(model,result.primal),
                        lift=base.propose_morse_lift_rows(model,result.primal),local_gram=propose_local_gram(model,result.primal),
                        conditional_gamma=propose_conditional_gamma(model,result.primal))
            if profiles and physical and "profile" in cuts and len(loc._graph_actions(N,physical))<=128:
                cuts["profile_tangent"]=profile_tangent_anchor(model,cuts["profile"][0],result.primal)
        else:
            break
    if split:
        support=tightened.box
        parent={}
        moment_hint=[]
        if proof and not proof["farkas"] and (carry or moment_leaf is not None):
            premise={"cuts":cuts,"dual":proof,"curve_coefficients":coeff}
            if moment_leaf is not None:
                narrowed,profile=force_moment_domain(tightened,premise,False)
                if narrowed is None:
                    return {"sextic_premise":premise}
                moment,floor=moment_leaf(cell=narrowed,inherited_profile=profile,split_hint=moment_hint)
                print(f"shell topology={mask} ordered_sextic_floor={None if floor is None else float(floor)}",flush=True)
                if moment is not None and (floor is None or floor>UPPER):
                    return {"sextic_premise":premise,"sparse_leaf":moment}
                if moment is None or floor<lower:
                    moment_hint.clear()
                if carry and narrowed!=support:
                    support=narrowed
                    parent.update(curve=premise,geometric=True)
            elif carry:
                narrowed=curve_support(tightened,proof,coeff)
                require(narrowed is not None,"missing shell marginal support")
                if narrowed!=support:
                    support=narrowed
                    parent["curve"]=premise
        if moment_hint and support[moment_hint[0]][0]<moment_hint[1]<support[moment_hint[0]][1]:
            e,cut=moment_hint
        else:
            e,cut=branch.k_choose_split(replace(tightened,box=support),result.primal) or loc._split(support if carry else box)
        row={"split":[e,str(cut)]}
        if carry and support!=box:
            row["parent_support"]=dict(parent,box=[list(map(str,b)) for b in support])
        return row
    return None


def fixed_shell_subtree(setup,physical,shell,checkpoint,cover,paired,cell,index,order,budget,deadline,seconds,*,
                        moment_options=None,cell_rays=False):
    # The ordered representative at this root is retained through ordinary
    # labeled bisections. Every ancestor dual then applies to the same points.
    directory=checkpoint.with_name(f"{checkpoint.stem}_{index}.parts")
    directory.mkdir(exist_ok=True)
    rows={p.name.removesuffix(".json.gz"):read_json(p) for p in directory.glob("*.json.gz")}
    previous=len(rows)
    def save(key,row):
        path=directory/f"{key}.json.gz"
        require(not path.exists(),"fixed shell subcell has another writer")
        write_json(path,row)
    floors=selected_seven_floors(physical)
    done=candidate_sublevel_partition(setup,cell,floors,rows,seconds=seconds,budget=budget,save=save,
                                      geometric_projection=True,physical=physical,shell_case=(shell,order),
                                      sextic=(cover,paired,seconds),deadline=deadline,moment_options=moment_options,cell_rays=cell_rays)
    print(f"shell topology={shell} parent={index} fixed_nodes={len(rows)} closed={done}",flush=True)
    proof={"fixed_partition":rows,"seven_floors":floors} if done else None
    return proof,len(rows)-previous


def complete_shell_force_tree(inst,mask,box,checkpoint,budget,seconds,deadline,physical=0,profiles=False,carry=False,*,moment_leaf=None,fixed_partition=None):
    """Keep complete rank subtrees and refine missing cells with ordered force moments."""
    baseline=read_json(checkpoint) if checkpoint.is_file() else {}
    supplement=checkpoint.with_name("force_"+checkpoint.name)
    nodes=read_json(supplement) if supplement.is_file() else {}
    made=0
    def visit(cell,i,order):
        nonlocal made
        key=str(i)
        row=nodes.get(key,baseline.get(key))
        if (key not in nodes and i<15 and row is not None and "split" in row
                and made<budget and monotonic()<deadline and not stopping()):
            proof=shell_force_root(inst,mask,cell,seconds,physical=physical,profiles=profiles,inherited_order=order)
            made+=1
            row={"ordered_force_cell":proof} if proof is not None else row
            nodes[key]=row
            write_json(supplement,nodes)
        if row is None:
            if made>=budget or monotonic()>=deadline or stopping():
                return None
            rank,estimate=propose_shell_rank(cell)
            used=1
            if estimate>float(UPPER) and shell_rank_floor(cell,rank)>UPPER:
                row={"rank":rank}
            elif fixed_partition is not None:
                proof,used=fixed_partition(cell,i,order,budget-made,deadline,seconds)
                if proof is None:
                    return None
                row={"ordered_force_cell":proof}
            else:
                proof=shell_force_root(inst,mask,cell,seconds,split=True,physical=physical,profiles=profiles,
                                       inherited_order=order,carry=carry,moment_leaf=moment_leaf)
                row=proof if "split" in proof else {"ordered_force_cell":proof}
            made+=used
            nodes[key]=row
            write_json(supplement,nodes)
            print(f"shell topology={mask} node={i} {next(iter(row))}",flush=True)
        if "split" not in row:
            return row
        children=[]
        if "parent_support" in row:
            # The parent's checked contraction contains a representative of
            # each surviving orbit. Both children now cover this smaller box.
            cell=tuple(tuple(map(F,b)) for b in row["parent_support"]["box"])
            order=()
        split=dict(row,orbit_maximum=True)
        orders=child_maximum_orders(mask,cell,split,order)
        for j,child in enumerate(partition_children(mask,cell,split,"colored",0)):
            result=visit(child,2*i+1+j,orders[j])
            if result is None:
                return None
            children.append(result)
        return dict(row,children=children)
    return visit(box,0,())


def publish_shell_prefix(count,mask):
    checkpoint=CHECKPOINTS/f"shell_tree_count_{count}_{mask}.json.gz"
    supplement=checkpoint.with_name("force_"+checkpoint.name)
    rows=read_json(checkpoint) if checkpoint.is_file() else {}
    if supplement.is_file():
        rows.update(read_json(supplement))
    nodes=leaves=0
    missing=[]
    def branch(i):
        nonlocal nodes,leaves
        row=rows.get(str(i))
        if row is None:
            missing.append(i)
            return {"open":True}
        nodes+=1
        if "split" in row:
            return dict(row,children=[branch(2*i+1),branch(2*i+2)])
        leaves+=1
        return row
    tree=branch(0)
    require(missing and leaves,"a shell prefix needs both certified and missing leaves")
    path=ARCHIVES/"shell_prefixes"/f"count_{count}_{mask}.{nodes}.json.gz"
    path.parent.mkdir(exist_ok=True)
    if path.exists():
        require(read_json(path)==tree,"conflicting shell prefix")
    else:
        write_json(path,tree)
    print(f"count={count} mask={mask} certified_leaves={leaves} open_subcells={sorted(missing)}",flush=True)


@lru_cache(maxsize=4)
def normal_force_cuts(n):
    # A sum of equilibrium equations cancels every internal pair. Keep one
    # side of each nontrivial cut, with vertex 0 on its complement.
    pairs=census.edges(n)
    return tuple(tuple((e,1 if subset>>i&1 else -1) for e,(i,j) in enumerate(pairs)
                       if ((subset>>i)^(subset>>j))&1) for subset in range(2,1<<n,2))


@lru_cache(maxsize=16384)
def normal_gamma_bin(i):
    return POTENTIAL.gamma_interval(Interval.rational(F(i,128),F(i+1,128)))


def normal_force_support(intervals,height):
    # The common face normal gives one scalar force per edge, in the same
    # orientation for both endpoints. Conservation constrains every cut.
    pairs=census.edges(len(height))
    differences=[height[i]-height[j] for i,j in pairs]
    gamma=[POTENTIAL.gamma_interval(q) for q in intervals]
    force=[g*h for g,h in zip(gamma,differences,strict=True)]
    virial=sum((g*h.square() for g,h in zip(gamma,differences,strict=True)),Interval.rational(0))
    if virial.lo>0 or virial.hi<0:
        return None
    lo=[f.lo for f in force]
    hi=[f.hi for f in force]
    for cut in normal_force_cuts(len(height)):
        a=sum(lo[e] if sign==1 else -hi[e] for e,sign in cut)
        b=sum(hi[e] if sign==1 else -lo[e] for e,sign in cut)
        if a>0 or b<0:
            return None
        for e,sign in cut:
            l,r=lo[e],hi[e]
            if sign==1:
                lo[e],hi[e]=max(l,r-b),min(r,l-a)
            else:
                lo[e],hi[e]=max(l,r+a),min(r,l+b)
    out=list(intervals)
    for e,(g,h,q) in enumerate(zip(gamma,differences,intervals,strict=True)):
        if h.lo<=0<=h.hi or (lo[e],hi[e])==(force[e].lo,force[e].hi):
            continue
        allowed=Interval(lo[e],hi[e])/h
        if allowed.lo<=g.lo and g.hi<=allowed.hi:
            continue
        l,r=q.bounds()
        first,last=(128*l).__floor__(),(128*r).__floor__()
        def possible(i):
            if i==0:
                return True
            cell=normal_gamma_bin(i)
            return cell.lo<=allowed.hi and allowed.lo<=cell.hi
        while first<=last and not possible(first):
            first+=1
        while last>=first and not possible(last):
            last-=1
        if last<first:
            return None
        out[e]=Interval.rational(max(l,F(first,128)),min(r,F(last+1,128)))
    return out


def face_support(instance,mask,box,order,*,normal_forces=False):
    """Intersect the mirror placements of the remaining atoms about anchor triangles."""
    require(instance.is_stationary and instance.d==3,"face force projection requires three-dimensional equilibrium")
    pairs=census.edges(instance.n)
    edges={p:e for e,p in enumerate(pairs)}
    def edge(i,j):
        return edges[min(i,j),max(i,j)]
    def positive_sqrt(q):
        return Interval(max(0,q.lo),q.hi).sqrt() if q.hi>=0 else None
    intervals=[Interval.rational(*domain) for domain in box]
    triangles=sorted(combinations(range(instance.n),3),key=lambda tri:sum(
        (box[e][1]-box[e][0])/box[e][0] for e in (edges[p] for p in combinations(tri,2))))
    for a,b,c in triangles[:6]:
        ab,ac,bc=(intervals[edge(i,j)] for i,j in ((a,b),(a,c),(b,c)))
        length=2*ab.sqrt()
        xc=(ab+ac-bc)/length
        yc=positive_sqrt(ac-xc.square())
        if yc is None:
            return None
        # The squared altitude is concave in the three squared side lengths.
        floor=min((y+z)/2-x/4-(y-z)**2/(4*x) for x,y,z in product(ab.bounds(),ac.bounds(),bc.bounds()))
        low=max(yc.lo,Interval.rational(max(0,floor)).sqrt().lo)
        if low>yc.hi:
            return None
        if not low:
            continue
        yc=Interval(low,yc.hi)
        free=[i for i in range(instance.n) if i not in (a,b,c)]
        qa,qb,qc=([intervals[edge(v,i)] for i in free] for v in (a,b,c))
        heights=[]
        for x,y,z in zip(qa,qb,qc,strict=True):
            along=(x-y+ab)/length
            perp=(x-z+ac-2*along*xc)/(2*yc)
            height=positive_sqrt(x-along.square()-perp.square())
            if height is None:
                return None
            heights.append(height)
        alternatives=[]
        for i,j in combinations(range(len(free)),2):
            e=edge(free[i],free[j])
            dx=(qa[i]-qa[j]-qb[i]+qb[j])/length
            dy=(qa[i]-qa[j]-qc[i]+qc[j]-2*dx*xc)/(2*yc)
            planar=dx.square()+dy.square()
            choices=[]
            for h in (heights[i]-heights[j],heights[i]+heights[j]):
                q=planar+h.square()
                l,r=max(intervals[e].lo,q.lo),min(intervals[e].hi,q.hi)
                choices.append(Interval(l,r) if l<=r else None)
            alternatives.append((e,i,j,choices))
        anchors=tuple(tuple(POTENTIAL.gamma_interval(intervals[edge(v,i)]) for i in free) for v in (a,b,c))
        free_edges={e for e,_,_,_ in alternatives}
        def minimum(e,q):
            return max(POTENTIAL.energy_range(*q.bounds())[0],-TAU if mask>>e&1 else -1)
        fixed=sum(minimum(e,q) for e,q in enumerate(intervals) if e not in free_edges)
        costs={e:tuple(None if q is None else minimum(e,q) for q in opts) for e,_,_,opts in alternatives}
        hull={}
        for bits in range(1<<(len(free)-1)):
            placed=[(e,opts[((bits>>i)^(bits>>j))&1]) for e,i,j,opts in alternatives]
            if any(q is None for _,q in placed):
                continue
            if fixed+sum(costs[e][((bits>>i)^(bits>>j))&1] for e,i,j,_ in alternatives)>instance.U:
                continue
            signed=[-h if bits>>i&1 else h for i,h in enumerate(heights)]
            if any(not (v.lo<=0<=v.hi) for row in anchors
                   for v in [sum((g*h for g,h in zip(row,signed,strict=True)),Interval.rational(0))]):
                continue
            if normal_forces:
                coordinates=[Interval.rational(0)]*instance.n
                for vertex,h in zip(free,signed,strict=True):
                    coordinates[vertex]=h
                domains=list(intervals)
                for e,q in placed:
                    domains[e]=q
                narrowed=normal_force_support(domains,coordinates)
                if narrowed is None:
                    continue
                placed=enumerate(narrowed)
            for e,q in placed:
                old=hull.get(e,q)
                hull[e]=Interval(min(old.lo,q.lo),max(old.hi,q.hi))
        if not hull:
            return None
        for e,q in hull.items():
            intervals[e]=q
    narrowed=tuple((max(a,l),min(b,h)) for (a,b),(l,h) in zip(box,(q.bounds() for q in intervals),strict=True))
    return None if any(a>b for a,b in narrowed) else loc._clip_order(narrowed,order)


def small_determinant(a):
    if len(a)==1:
        return a[0][0]
    if len(a)==2:
        return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    x,y,z = a
    return (x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])
            +x[2]*(y[0]*z[1]-y[1]*z[0]))


def radon_parts_separated(C,left,right):
    """Strict positivity of -z'Cz for differences of points on two simplices."""
    z = [len(right) if i in left else -len(left) for i in range(len(C))]
    if sum(z[i]*z[j]*C[i][j] for i,j in combinations(range(len(C)),2))>=0:
        return False
    # Normalize the positive and negative coefficients of the affine
    # dependence separately to sum to one. On each face the objective
    # is quadratic in at most three free barycentric coordinates.
    for p in range(1,len(left)+1):
        for positives in combinations(left,p):
            a,*rest_a = positives
            for q in range(1,len(right)+1):
                for negatives in combinations(right,q):
                    b,*rest_b = negatives
                    base = (a,b)
                    axes = [(i,a) for i in rest_a]+[(b,j) for j in rest_b]
                    def gram(v,w):
                        i,j = v
                        k,l = w
                        return C[i][l]+C[j][k]-C[i][k]-C[j][l]
                    c = gram(base,base)
                    if c<=0:
                        return False
                    if not axes:
                        continue
                    g = [gram(base,v) for v in axes]
                    H = [[gram(v,w) for w in axes] for v in axes]
                    # A singular interior minimum extends along its null
                    # direction to a boundary face with the same value.
                    if H[0][0]<=0 or len(H)>1 and H[0][0]*H[1][1]<=H[0][1]**2:
                        continue
                    det = small_determinant(H)
                    if det<=0:
                        continue
                    nums = [small_determinant([[(-g[i] if j==k else v) for j,v in enumerate(row)]
                                               for i,row in enumerate(H)]) for k in range(len(axes))]
                    if (min(nums)>=0 and sum(nums[:len(rest_a)])<=det and sum(nums[len(rest_a):])<=det
                            and c*det+sum(x*y for x,y in zip(g,nums))<=0):
                        return False
    return True


@lru_cache(maxsize=32768)
def excluded_five_box(bounds):
    """Forbid a five-point distance box with no admissible Radon partition."""
    require(len(bounds)==10 and all(type(l) is int and type(h) is int and 0<=l<=h for l,h in bounds),
            "invalid five-point distance box")
    pairs = census.edges(5)
    for vertices in combinations(range(5),3):
        sides = [bounds[pairs.index(edge)] for edge in combinations(vertices,2)]
        for i,(lo,_) in enumerate(sides):
            a,b = sides[(i+1)%3][1],sides[(i+2)%3][1]
            if lo>a+b and (lo-a-b)**2>4*a*b:
                return True
    for bits in range(1,16):
        # A centered null vector has both signs. Negate it to fix the sign
        # of the last entry. Zero entries may be assigned to either part.
        C = [[0]*5 for _ in range(5)]
        for (i,j),(lo,hi) in zip(pairs,bounds,strict=True):
            C[i][j] = C[j][i] = lo if ((bits>>i)^(bits>>j))&1 else hi
        # This corner maximizes z^T C z for this sign pattern. If its
        # anchored Gram is positive definite then z^T C z < 0. Five
        # Cartesian points in R^3 always have a nonzero affine dependence.
        A = [[C[i][4]+C[j][4]-C[i][j] for j in range(4)] for i in range(4)]
        previous = 1
        for j in range(4):
            pivot = A[j][j]
            if pivot<=0:
                left = [i for i in range(5) if bits>>i&1]
                right = [i for i in range(5) if not bits>>i&1]
                if not radon_parts_separated(C,left,right):
                    return False
                break
            if j<3:
                for k in range(j+1,4):
                    for l in range(j+1,4):
                        A[k][l] = (pivot*A[k][l]-A[k][j]*A[j][l])//previous
                previous = pivot
    return True


@lru_cache(maxsize=4)
def five_edge_sets(n):
    pairs = census.edges(n)
    return tuple(tuple(pairs.index(p) for p in combinations(vertices,2)) for vertices in combinations(range(n),5))


def radial_conflict(box,bins,slack,hits,*,size=N):
    """A low-budget point can leave fewer than 'hits' of its cheap edge bands."""
    require(type(hits) is int and 1<=hits<=4,"invalid five-point hitting bound")
    minima=[min(v for _,_,v in row) for row in bins]
    spare=slack-sum(minima)
    if spare<0:
        return True
    limits=[]
    varying=0
    for e,(row,m,(a,b)) in enumerate(zip(bins,minima,box,strict=True)):
        cheap=[(l,h) for l,h,v in row if hits*(v-m)<=spare]
        low=(4096*min(l for l,h in cheap)).__floor__()
        high=(4096*max(h for l,h in cheap)).__ceil__()
        limits.append((low,high))
        if 4096*a<low or 4096*b>high:
            varying |= 1<<e
    forbidden=set()
    for edges in five_edge_sets(size):
        if excluded_five_box(tuple(limits[e] for e in edges)):
            bits=varying & sum(1<<e for e in edges)
            if not bits:
                return True
            forbidden.add(bits)
    def possible(patterns,k):
        if not patterns:
            return True
        if not k:
            return False
        choices=min(patterns,key=int.bit_count)
        while choices:
            bit=choices & -choices
            choices-=bit
            if possible([p for p in patterns if not p&bit],k-1):
                return True
        return False
    return not possible(forbidden,hits-1)


def inherited_conflict(cell,ancestor,hits):
    parent,(coeffs,minima,slack),_=ancestor
    bins=[]
    for (a,b),(l,h),raw,m in zip(cell,parent,coeffs,minima,strict=True):
        kept=[(max(a,x),min(b,y),v-m) for x,y,v in curve_cost_cells(l,h,tuple(map(F,raw))) if a<=y and x<=b]
        if not kept:
            return True
        bins.append(kept)
    return radial_conflict(cell,bins,slack,hits)


def contract_rank_budget(instance,box,proof,*,packed=False):
    """Project a proved rank-distance and virial energy budget on each edge."""
    centers,t,h,brackets=proof
    require(type(t) is int and t>=0 and type(h) is int and (instance.is_stationary or h==0)
            and len(box)==comb(instance.n,2),"invalid geometric budget multipliers")
    distance=shell_rank_distance(centers,brackets,instance.n)
    unit=8*SHELL_SCALE*(SHELL_SCALE*SHELL_SLICES)**2
    endpoints=[((a*SHELL_SCALE).__floor__(),(b*SHELL_SCALE).__ceil__()) for a,b in box]
    bins=[shell_quadratic_bins(a,b,t,t*c,t*c*c,h) for (a,b),c in zip(endpoints,centers,strict=True)]
    minima=list(map(min,bins))
    spare=((instance.U-F(t,SHELL_SCALE)*distance)*unit).__floor__()-sum(minima)
    if spare<0:
        return None
    if packed:
        options=[]
        for (lo,hi),(a,b),cost in zip(box,endpoints,bins,strict=True):
            q=[F(a*SHELL_SLICES+(b-a)*j,SHELL_SCALE*SHELL_SLICES) for j in range(len(cost)+1)]
            options.append([(max(lo,l),min(hi,h),v) for l,h,v in zip(q,q[1:],cost) if l<=hi and lo<=h])
        if any(radial_conflict(box,options,spare+sum(minima),k,size=instance.n) for k in range(1,5)):
            return None
    result=[]
    for (lo,hi),(a,b),cost,m in zip(box,endpoints,bins,minima,strict=True):
        kept=[j for j,v in enumerate(cost) if v<=spare+m]
        q=lambda j:F(a*SHELL_SLICES+(b-a)*j,SHELL_SCALE*SHELL_SLICES)
        interval=max(lo,q(kept[0])),min(hi,q(kept[-1]+1))
        if interval[0]>interval[1]:
            return None
        result.append(interval)
    return tuple(result)


def heptamer_cover_model(instance,code,cap,interval):
    """A nonstationary deletion with a distinguished maximum in an edge orbit."""
    child=replace(instance,n=7,U=cap,is_stationary=False)
    raw=sdp.initial_box(child,code)
    orbit=min((o for o in moment_geometry(7).edge_orbits(code) if not code or code>>o[0]&1),
              key=lambda o:(len(o),o))
    pivot=orbit[0]
    order=tuple((pivot,e) for e in orbit[1:])
    cell=list(raw)
    a,b=interval
    require(raw[pivot][0]<=a<=b<=raw[pivot][1],"fragment distance cell outside root")
    cell[pivot]=a,b
    box=base.sublevel_support(BoxModelSpec(child,code,tuple(cell),{},order=order),LOWER[6])
    if box is not None:
        box=base.contract_rank(7,box,order)
    if box is None:
        return None,pivot,order
    model=sdp.make_model(child,code,box,is_stationary=False,symmetry=False,order=order,order_rlt=True)
    model=base.with_integrated_pair_rows(base.with_subcluster_rows(model,base.START_BOUNDS|LOWER))
    rows=[base.ExactRow(sdp.energy_objective(model),cap,"fragment_energy_ceiling")]
    bounds=table_bounds()
    for size,g,edges in induced(7,code,(5,6)):
        floor=bounds[size,g]
        if floor is None:
            return None,pivot,order
        if floor>LOWER[size]:
            terms={j:-w for e in edges for j,w in sdp._energy_terms(model.variables,e)}
            rows.append(base.ExactRow(terms,-floor,"induced_fragment_floor"))
    return replace(model,inequalities=(*model.inequalities,*rows)),pivot,order


def heptamer_cover_intervals(instance,code,pieces):
    raw=sdp.initial_box(replace(instance,n=7,is_stationary=False),code)
    orbit=min((o for o in moment_geometry(7).edge_orbits(code) if not code or code>>o[0]&1),
              key=lambda o:(len(o),o))
    a,b=raw[orbit[0]]
    split=[a+(b-a)*F(i,pieces)**2 for i in range(pieces+1)]
    return zip(split,split[1:])


def fragment_cover_name(code,cap):
    return f"7_{code}_{cap.numerator}_{cap.denominator}.json.gz"


def construct_heptamer_cover(instance,code,cap,pieces,seconds):
    require(1<=pieces<=16 and (7,code) in table_bounds(),"unknown heptamer cover")
    path=ARCHIVES/"fragment_covers"/fragment_cover_name(code,cap)
    if path.exists():
        return
    leaves=[]
    for interval in heptamer_cover_intervals(instance,code,pieces):
        model,pivot,order=heptamer_cover_model(instance,code,cap,interval)
        leaf={}
        if model is not None:
            result=sdp.solve(model,seconds=seconds)
            if result.certificate:
                leaf["energy"]=result.certificate
            if not result.certificate or not (result.certificate["farkas"] or result.lower>cap):
                group=[p for p in loc._graph_actions(7,code) if p[pivot]==pivot]
                orbits=sorted({tuple(sorted({p[e] for p in group})) for e in range(21)})
                targets=[]
                for orbit in orbits:
                    e=orbit[0]
                    for sign in (1,-1):
                        objective={model.variables["s"][e]:sign}
                        proposal=sdp.solve(model,objective=objective,seconds=seconds)
                        if not proposal.certificate:
                            continue
                        if proposal.certificate["farkas"]:
                            leaf={"energy":proposal.certificate}
                            break
                        endpoints=model.box[e]
                        floor=proposal.lower
                        if floor>sign*endpoints[sign<0]+F(1,1024):
                            targets.append([e,sign,proposal.certificate])
                    else:
                        continue
                    break
                else:
                    leaf["coordinates"]=targets
        leaves.append(leaf)
        print(f"heptamer {code} cell={len(leaves)}/{pieces} coordinate_duals={len(leaf.get('coordinates',()))}",flush=True)
    path.parent.mkdir(exist_ok=True)
    write_json(path,{"code":code,"cap":str(cap),"leaves":leaves})


@lru_cache(maxsize=16)
def heptamer_cover_cells(instance,path,replay,audit=None):
    data=read_json(path)
    code,cap,leaves=data["code"],F(data["cap"]),data["leaves"]
    require(type(code) is int and (7,code) in table_bounds() and 1<=len(leaves)<=16
            and path.name==fragment_cover_name(code,cap),"unrelated fragment cover")
    checker=sdp.replay_certificate if replay else sdp.certificate_bound
    cells=[]
    for interval,leaf in zip(heptamer_cover_intervals(instance,code,len(leaves)),leaves,strict=True):
        model,pivot,order=heptamer_cover_model(instance,code,cap,interval)
        if model is None:
            require(not leaf,"unexpected certificate on empty fragment")
            continue
        if audit is not None:
            audit(model)
        require(set(leaf)<={"energy","coordinates"},"unrecognized fragment certificate")
        floor=table_bounds()[7,code]
        if floor is None:
            continue
        if "energy" in leaf:
            dual=leaf["energy"]
            v=checker(model,dual)
            if dual["farkas"] or v>cap:
                require(not dual["farkas"] or v>0,"nonpositive fragment ray")
                require("coordinates" not in leaf,"bounds attached to an excluded fragment")
                continue
            floor=max(floor,v)
        box=list(model.box)
        stabilizer=[p for p in loc._graph_actions(7,code) if p[pivot]==pivot]
        for e,sign,dual in leaf["coordinates"]:
            require(type(e) is int and 0<=e<21 and type(sign) is int and sign in (-1,1)
                    and not dual["farkas"],"invalid fragment coordinate objective")
            v=checker(model,dual,objective={model.variables["s"][e]:sign})
            # Outward rounding avoids gratuitously large rational comparisons
            # when thousands of labeled placements share a coordinate.
            v=F((v*4096).__floor__(),4096)
            for f in {p[e] for p in stabilizer}:
                a,b=box[f]
                box[f]=(max(a,v),b) if sign>0 else (a,min(b,-v))
        if all(a<=b for a,b in box):
            box=loc._clip_order(tuple(box),order)
            if box is not None:
                cells.append((box,order,floor))
    return cap,tuple(cells)


def fragment_rank_cells(instance,path,proofs,replay):
    cap,leaves=heptamer_cover_cells(instance,path,replay)
    require(len(proofs)==len(leaves),"missing embedded fragment rank budget")
    child=replace(instance,n=7,U=cap,is_stationary=False)
    cells=[]
    for (box,order,lower),rank in zip(leaves,proofs,strict=True):
        c,t,h,brackets=rank
        require(h==0,"isolated virial used in an embedded heptamer")
        new=contract_rank_budget(child,box,rank,packed=True)
        if new is None:
            continue
        new=loc._clip_order(new,order)
        if new is None:
            continue
        v=F(t,SHELL_SCALE)*shell_rank_distance(c,brackets,7)+sum(
            shell_quadratic_floor((a*SHELL_SCALE).__floor__(),(b*SHELL_SCALE).__ceil__(),t,t*z,t*z*z,0)
            for (a,b),z in zip(new,c,strict=True))
        if v<=cap:
            cells.append((new,order,max(v,lower)))
    return cap,tuple(cells)


@lru_cache(maxsize=16)
def proposed_fragment_ranks(instance,path):
    _,leaves=heptamer_cover_cells(instance,path,False)
    proofs=[propose_shell_rank(box,size=7,stationary=False)[0] for box,_,_ in leaves]
    return proofs if fragment_rank_cells(instance,path,proofs,False)[1]!=leaves else None


@lru_cache(maxsize=16)
def distinct_fragment_placements(code,domain,order):
    """Quotient identical labeled boxes and order constraints before intersecting the parent."""
    placements=set()
    for action in loc._graph_actions(7,code):
        inverse={j:i for i,j in enumerate(action)}
        comparisons=tuple(sorted((inverse[e],inverse[f]) for e,f in order))
        placements.add((tuple(domain[j] for j in action),comparisons))
    return tuple(sorted(placements))


def labeled_fragment_cases(instance,physical,cell,edges,code,path,replay,ranks=None,lower_path=None):
    cap,leaves=(heptamer_cover_cells(instance,path,replay) if ranks is None else
                fragment_rank_cells(instance,path,ranks,replay))
    if lower_path is not None:
        lower_cap,inner=heptamer_cover_cells(instance,lower_path,replay)
        require(lower_cap<cap,"nested fragment caps out of order")
        bands=[]
        for box,order,floor in leaves:
            if floor<=cap:
                # In the band lower_cap < E <= cap the larger source applies.
                bands.append((box,order,max(floor,lower_cap)))
            if floor>lower_cap:
                continue
            for nested,nested_order,lower in inner:
                require(nested_order==order,"fragment covers use different maximum edges")
                if lower>lower_cap:
                    continue
                # Below both caps the same graph action can place the same
                # actual maximum at the common pivot, even in the event of ties.
                common=tuple((max(a,l),min(b,h)) for (a,b),(l,h) in zip(box,nested,strict=True))
                if all(a<=b for a,b in common):
                    common=loc._clip_order(common,order)
                    if common is not None:
                        bands.append((common,order,max(floor,lower)))
        leaves=bands
    label,image=fragment_profile_embedding(physical,edges)
    require(label==code,"embedded cover has a different fragment graph")
    # In the above-cap alternative the entire input box remains admissible.
    # A sublevel at U excludes that alternative only if the complement proves it.
    outside=sum(max(POTENTIAL.energy_range(*cell[e])[0],-TAU if physical>>e&1 else -1)
                for e in range(EDGE_COUNT) if e not in edges)
    cases=set()
    if instance.U-outside>cap:
        cases.add((tuple(cell[e] for e in edges),(),cap))
    inverse={k:i for i,k in enumerate(image)}
    for domain,order,lower in leaves:
        if lower+outside>instance.U:
            continue
        for placed,relations in distinct_fragment_placements(code,domain,order):
            coords=tuple(placed[j] for j in image)
            clipped=tuple((max(a,cell[e][0]),min(b,cell[e][1])) for (a,b),e in zip(coords,edges,strict=True))
            if any(a>b for a,b in clipped):
                continue
            comparisons=tuple(sorted((inverse[e],inverse[f]) for e,f in relations))
            clipped=loc._clip_order(clipped,comparisons)
            if clipped is not None:
                cases.add((clipped,comparisons,lower))
    return cases


def intersect_fragment_placements(left_edges,right_edges,left,right):
    """Bitsets of placements compatible on every shared physical edge."""
    shared=[(i,right_edges.index(e)) for i,e in enumerate(left_edges) if e in right_edges]
    @lru_cache(maxsize=None)
    def overlaps(j,a,b):
        return sum(1<<k for k,(box,_,_) in enumerate(right) if a<=box[j][1] and box[j][0]<=b)
    masks=[]
    for box,_,_ in left:
        bits=(1<<len(right))-1
        for i,j in shared:
            bits &= overlaps(j,*box[i])
            if not bits:
                break
        masks.append(bits)
    return masks


def embedded_seven_cover(instance,physical,cell,tag,selection,paired,source=None,*,replay=False,fixed=(),ranks=None,lower_source=None):
    """Project a shared-distance cover and average simultaneous deletion floors."""
    size,code=selection
    bounds=with_seven_floors(table_bounds(),selected_seven_floors(physical))
    require(size==7 and type(code) is int and (size,code) in bounds,"unknown seven-vertex cover")
    fragments=list(induced(N,physical,(size,)))
    selected=[edges for _,g,edges in fragments if g==code]
    if not selected:
        return cell,()
    placements={}
    if source is not None:
        source_cap=F(source)
        path=ARCHIVES/"fragment_covers"/fragment_cover_name(code,source_cap)
        lower_path=(ARCHIVES/"fragment_covers"/fragment_cover_name(code,F(lower_source))
                    if lower_source is not None else None)
        for edges in selected[:2]:
            cases=labeled_fragment_cases(instance,physical,cell,edges,code,path,replay,ranks,lower_path)
            if not cases:
                return None,()
            placements[edges]=tuple(sorted(cases,key=lambda case:(case[2],case[0],case[1])))
            narrowed=list(cell)
            for i,e in enumerate(edges):
                narrowed[e]=(min(box[i][0] for box,_,_ in cases),max(box[i][1] for box,_,_ in cases))
            cell=tuple(narrowed)
    joint_masks=None
    selected_indices=()
    if len(placements)==2:
        left,right=selected[:2]
        joint_masks=intersect_fragment_placements(left,right,placements[left],placements[right])
        if not any(joint_masks):
            return None,()
        selected_indices=tuple(i for i,(_,_,edges) in enumerate(fragments) if edges in placements)
    profiled={}
    if str(code) in proved_fragment_profiles():
        floor,terms=fragment_marginals(instance,code)
        for edges in selected:
            label,image=fragment_profile_embedding(physical,edges)
            require(label==code,"different embedded graph")
            profiled[edges]=(floor,tuple(terms[j] for j in image))
    # These intervals cover every position of this labeled shared distance,
    # including ties and both endpoints. No isolated equilibrium is assumed.
    common=set(selected[0])
    if len(selected)>1:
        common.intersection_update(selected[1])
    split=max(common,key=lambda e:(cell[e][1]-cell[e][0],-e))
    a,b=cell[split]
    points=[a+(b-a)*F(j,8) for j in range(9)]
    floors=[]
    domains=[]
    paired_floors=[]
    for lo,hi in zip(points,points[1:]):
        sub=list(cell)
        sub[split]=lo,hi
        sub=base.contract_geometry(N,tuple(sub),())
        if sub is None:
            continue
        energy=[max(POTENTIAL.energy_range(l,r)[0],-TAU if physical>>e&1 else -1)
                for e,(l,r) in enumerate(sub)]
        total=sum(energy)
        values=[]
        admissible={}
        for _,g,edges in fragments:
            if bounds[size,g] is None:
                return None,()
            direct=sum(energy[e] for e in edges)
            v=max(bounds[size,g],direct)
            if edges in profiled:
                floor,terms=profiled[edges]
                v=max(v,floor+sum(fragment_cell_excess(*term,*sub[e])
                                   for e,term in zip(edges,terms,strict=True)))
            if edges in placements:
                admitted=0
                compatible=[]
                for n,(domain,order,floor) in enumerate(placements[edges]):
                    clipped=tuple((max(a,sub[e][0]),min(b,sub[e][1]))
                                  for (a,b),e in zip(domain,edges,strict=True))
                    if all(a<=b for a,b in clipped) and loc._clip_order(clipped,order) is not None:
                        compatible.append(floor)
                        admitted |= 1<<n
                admissible[edges]=admitted
                if not compatible:
                    break
                v=max(v,min(compatible))
            if v+total-direct>instance.U:
                break
            values.append(v)
        else:
            if joint_masks is not None:
                i,j=selected_indices
                joint=None
                for k,bits in enumerate(joint_masks):
                    if not (admissible[left]>>k)&1:
                        continue
                    bits &= admissible[right]
                    if bits:
                        # Right placements are sorted by their certified energy.
                        n=(bits&-bits).bit_length()-1
                        floor=max(values[i],placements[left][k][2])+max(values[j],placements[right][n][2])
                        joint=floor if joint is None else min(joint,floor)
                if joint is None:
                    continue
                paired_floors.append(joint)
            floors.append(values)
            domains.append(sub)
    if not domains:
        return None,()
    hull=tuple((min(a for a,b in vals),max(b for a,b in vals)) for vals in zip(*domains,strict=True))
    if not paired:
        return hull,()
    # All labeled deletions (including other fragment graphs) participate.
    # A class with identical orbit counts is invariant under Aut(tag), so
    # averaging its inequalities leaves uniform coefficients on each orbit.
    orbits=edge_orbits(tag,fixed)
    counts=[tuple(len(set(edges).intersection(orbit)) for orbit in orbits) for _,_,edges in fragments]
    grouped=defaultdict(list)
    for i in range(len(fragments)):
        grouped[counts[i]].append(min(v[i] for v in floors))
    for i,j in combinations(range(len(fragments)),2):
        key=tuple(a+b for a,b in zip(counts[i],counts[j],strict=True))
        grouped[key].append(min(paired_floors) if (i,j)==selected_indices else min(v[i]+v[j] for v in floors))
    return hull,tuple(sorted((k,sum(v)/len(v)) for k,v in grouped.items()))


@lru_cache(maxsize=4)
def ordered_force_data(instance,physical,replay):
    path=ARCHIVES/"root_bounds"/f"{physical}.json.gz"
    data=read_json(path)
    model=force_root_model(instance,physical,table_bounds(),data["cuts"],data["residuals"])
    require(model is not None and not data["proof"]["farkas"] and "curve_coefficients" in data,
            "missing ordered force budget")
    slacks=[]
    box=curve_support(model,data["proof"],data["curve_coefficients"],replay=replay,slack_rows=slacks)
    require(box is not None and len(slacks)==1,"open physical root lacks its scalar slack")
    geometry=parent_geometric_rows(model,data["proof"],slacks[0])
    return model,box,slacks[0],geometry


@lru_cache(maxsize=4)
def ordered_force_budget(instance,physical,replay,packed=False):
    model,box,(coeffs,minima,slack),geometry=ordered_force_data(instance,physical,replay)
    row=geometry[-1]
    box=contract_lifted_budget(box,model.variables,row,model.order,packed=packed)
    if box is None:
        return None,None
    if packed:
        bins=[]
        for (a,b),(l,h),raw,m in zip(box,model.box,coeffs,minima,strict=True):
            options=[(max(a,x),min(b,y),v-m) for x,y,v in curve_cost_cells(l,h,tuple(map(F,raw))) if a<=y and x<=b]
            if not options:
                return None,None
            bins.append(options)
        if any(radial_conflict(box,bins,slack,k) for k in range(1,5)):
            return None,None
        # Add the most restrictive deletion budget to the same physical
        # radial costs before minimizing. The omitted vertex may have a
        # much smaller budget than the other seven vertices.
        bounds=with_seven_floors(table_bounds(),selected_seven_floors(physical))
        deletions=[]
        all_edges=set(range(EDGE_COUNT))
        for _,code,fragment in induced(N,physical,(7,)):
            lower=bounds[7,code]
            if lower is None:
                return None,None
            star=all_edges.difference(fragment)
            ceiling=instance.U-lower
            spare=ceiling-sum(-TAU if physical>>e&1 else -1 for e in star)
            deletions.append((spare,tuple(sorted(star)),ceiling))
        _,star,ceiling=min(deletions)
        costs={e:[max(POTENTIAL.energy_range(a,b)[0],-TAU if physical>>e&1 else -1) for a,b,_ in bins[e]] for e in star}
        for w in (1,4):
            combined=[[(a,b,v+w*c) for (a,b,v),c in zip(row,costs[e],strict=True)] if e in costs else row
                      for e,row in enumerate(bins)]
            if any(radial_conflict(box,combined,slack+w*ceiling,k) for k in range(1,5)):
                return None,None
    return box,force_curve_profile(instance,box,coeffs,minima,slack)


def force_curve_profile(instance,box,coeffs,minima,slack):
    # The exact parent profile contains q, q², u, u², gamma and tau.
    # Retain V and tau exactly and minorize the remaining radial fields.
    edges={}
    for e,((a,b),raw,minimum) in enumerate(zip(colored_support(box),coeffs,minima,strict=True)):
        l,h,u,w,g,t=map(F,raw)
        u+=2*w
        points=[]
        for q in (a,(a+b)/2,b):
            z=Interval.rational(q)
            points.append((u*POTENTIAL.u_interval(z)+g*POTENTIAL.gamma_interval(z)).midpoint().bounds()[0])
        f0,fm,f1=points
        if a==b:
            return None
        slope=4*fm-3*f0-f1
        quad=2*(f0+f1-2*fm)
        c=quad/(b-a)**2
        d=slope/(b-a)-2*c*a
        unit=1<<32
        c,d=(F(round(v*unit),unit) for v in (c,d))
        k=min(curve_piece_floor(a+(b-a)*F(i,4),a+(b-a)*F(i+1,4),(-d,-c,u,F(0),g,F(0)))
              for i in range(4))
        # P is expressed in x=(q-a)/(b-a). Its negative minorizes
        # (l+d)q+(h+c)q² + k on this normalization.
        l,h=l+d,h+c
        poly=(-(k+l*a+h*a*a),-(l+2*h*a)*(b-a),-h*(b-a)**2)
        edges[e]=((a,b),poly,w,t,minimum)
    return instance.U-slack,edges



def force_moment_domain(model,premise,replay):
    require(set(premise)=={"cuts","dual","curve_coefficients"} and not premise["dual"]["farkas"],
            "invalid force premise for a sparse moment cell")
    slacks=[]
    box=curve_support(model,premise["dual"],premise["curve_coefficients"],replay=replay,slack_rows=slacks)
    require(box is not None and len(slacks)==1,"open force node lacks its radial slack")
    geometry=parent_geometric_rows(model,premise["dual"],slacks[0])[-1]
    box=contract_lifted_budget(box,model.variables,geometry,model.order,packed=True)
    return (None,None) if box is None else (box,force_curve_profile(model.instance,box,*slacks[0]))


def graph_cover_kind(mask):
    for field,suffix in (("fixed","moment_cover"),("mean","mean_cover")):
        if (ARCHIVES/f"{mask}.{suffix}.json.gz").is_file():
            return field
    return None


@lru_cache(maxsize=12)
def graph_cover_records(instance,mask,kind):
    require(kind in ("fixed","mean") and mask!=0,"unrelated native moment cover")
    suffix="moment_cover" if kind=="fixed" else "mean_cover"
    data=read_json(ARCHIVES/f"{mask}.{suffix}.json.gz")
    leaves=data["leaves"]
    source=instance_from_setup(read_json(SETUP))
    require(instance.U<=source.U and instance.diameter<=source.diameter and
            replace(instance,U=source.U,diameter=source.diameter)==source,"different graph cover instance")
    root=sdp.initial_box(source,mask)
    rounds=data.get("extrema_rounds",0)
    if rounds:
        history=read_json(ARCHIVES/f"{mask}.extrema.json.gz")
        require(type(rounds) is int and 0<rounds<=len(history) and history[rounds-1]["box"] is not None,
                "missing graph cover extrema")
        root=tuple(tuple(map(F,b)) for b in history[rounds-1]["box"])
    cells=(((box,None) for box in fixed_edge_cells(mask,root,len(leaves))) if kind=="fixed" else
           orbit_mean_cells(mask,root,len(leaves),data.get("mean_power",1)))
    return source,tuple((box,mean,leaf) for (box,mean),leaf in zip(cells,leaves,strict=True))


@lru_cache(maxsize=12)
def surviving_graph_cover(instance,mask,kind,replay):
    source,records=graph_cover_records(instance,mask,kind)
    retained=[]
    for box,mean,leaf in records:
        floor=F(leaf["floor"])
        if replay:
            require(checked_cell_floor(source,mask,box,mean,leaf["proof"])==floor,
                    "native graph cover leaf differs from its dual")
        if floor<=instance.U:
            retained.append((box,mean))
    return tuple(retained)


def graph_cover_support(instance,mask,cell,kind,replay):
    compatible=[]
    for box,mean in surviving_graph_cover(instance,mask,kind,replay):
        sub=[(max(a,l),min(b,h)) for (a,b),(l,h) in zip(box,cell,strict=True)]
        if any(a>b for a,b in sub):
            continue
        if mean is not None:
            orbit,left,right=mean
            lo=sum(sub[e][0] for e in orbit)
            hi=sum(sub[e][1] for e in orbit)
            if lo>len(orbit)*right or hi<len(orbit)*left:
                continue
            for e in orbit:
                a,b=sub[e]
                sub[e]=max(a,len(orbit)*left-hi+b),min(b,len(orbit)*right-lo+a)
        compatible.append(sub)
    if not compatible:
        return None
    return tuple((min(l for l,h in intervals),max(h for l,h in intervals))
                 for intervals in zip(*compatible,strict=True))


def exchangeable_axis(instance,physical,tag,cell):
    # The distinguished pair is (0,1). Permuting the remaining six vertices
    # preserves this entire labeled input domain, before any contraction.
    return tag==1 and physical in (0,1) and cell==(sdp.initial_box(instance,1) if physical else shell_box(instance,1))


@lru_cache(maxsize=12)
def closest_axis_polynomials(box):
    """Denominator-cleared dot product and 60-degree bound in the plane normal to (0,1)."""
    pairs=census.edges(N)
    def q(i,j):
        e=pairs.index((i,j))
        a,b=box[e]
        return {0:a,moment_code((e,)):b-a}
    mul=polynomial_product
    add=polynomial_sum
    axis=q(0,1)
    x=[add((1,axis),(1,q(0,i)),(-1,q(1,i))) for i in (2,3)]
    radial=[add((4,mul(axis,q(0,i))),(-1,mul(v,v))) for i,v in zip((2,3),x,strict=True)]
    ch=add((1,q(0,2)),(1,q(0,3)),(-1,q(2,3)))
    dot=add((2,mul(axis,ch)),(-1,mul(*x)))
    # In the projection, radial[i]=4*q01*|v_i|² and dot=4*q01*(v_2.v_3).
    # Among six nonzero rays some angular gap is at most 2*pi/6. If a ray
    # vanishes, either inequality holds for any pair containing it.
    return dot,add((4,mul(dot,dot)),(-1,mul(*radial)))


def sextic_domain(instance,physical,cell,receipt,*,replay=False):
    require(set(receipt)<={"rank_budget","cover","paired","coloring","source_cap","ordered_force_root","face_support","fixed_edges","packed_rank","packed_force","fragment_ranks","closest_axis_pair","lower_source_cap","graph_cover","normal_forces"} and ("source_cap" not in receipt or "cover" in receipt) and
            ("lower_source_cap" not in receipt or "source_cap" in receipt) and
            ("paired" not in receipt or receipt["paired"] is True and "cover" in receipt),
            "invalid sextic domain")
    require(("fragment_ranks" not in receipt or "source_cap" in receipt) and
            ("packed_force" not in receipt or "ordered_force_root" in receipt) and
            ("packed_rank" not in receipt or "rank_budget" in receipt),"unattached geometric bin cover")
    if "closest_axis_pair" in receipt:
        require(receipt["closest_axis_pair"] is True and "ordered_force_root" not in receipt and
                exchangeable_axis(instance,physical,receipt.get("coloring"),cell) and
                receipt.get("fixed_edges")==[census.edges(N).index((2,3))],"unproved axial relabeling")
    external=None
    if "ordered_force_root" in receipt:
        require(receipt["ordered_force_root"] is True and physical!=0 and cell==sdp.initial_box(instance,physical),
                "ordered force budget needs the full physical graph domain")
        packed=receipt.get("packed_force",False)
        require(type(packed) is bool,"invalid ordered force bin selector")
        cell,external=ordered_force_budget(instance,physical,replay,packed)
        if cell is None:
            return None,None,(),None
    if "graph_cover" in receipt:
        cell=graph_cover_support(instance,physical,cell,receipt["graph_cover"],replay)
        if cell is None:
            return None,None,(),None
    bounds=with_seven_floors(table_bounds(),selected_seven_floors(physical))
    box=fragment_exclusion_support(instance,physical,cell,(),rank=True,prior=LOWER,
                                   short_cut=instance.r_min,radon=True,fragment_bounds=bounds)
    normal=receipt.get("normal_forces",False)
    require(type(normal) is bool and (not normal or receipt.get("face_support") is True),
            "normal force projection needs an anchor face")
    if "face_support" in receipt:
        require(receipt["face_support"] is True,"invalid face contraction")
        if box is not None:
            box=face_support(instance,physical,box,(),normal_forces=normal)
    if box is not None and "rank_budget" in receipt:
        packed=receipt.get("packed_rank",False)
        require(type(packed) is bool,"invalid rank-bin selector")
        box=contract_rank_budget(instance,box,receipt["rank_budget"],packed=packed)
    if box is None:
        return None,None,(),None
    tag=receipt.get("coloring",physical)
    require(type(tag) is int and 0<=tag<1<<EDGE_COUNT,"invalid sextic coloring")
    if "cover" in receipt:
        box,rows=embedded_seven_cover(instance,physical,box,tag,receipt["cover"],receipt.get("paired",False),receipt.get("source_cap"),replay=replay,fixed=tuple(receipt.get("fixed_edges",())),ranks=receipt.get("fragment_ranks"),lower_source=receipt.get("lower_source_cap"))
    else:
        rows=()
    if box is not None:
        # A moment coordinate needs positive width even when a contractor
        # pins a distance to one point. Widen only inside the input cell.
        box=tuple((lo,hi) if lo<hi else (max(a,lo-F(1,4096)),min(b,hi+F(1,4096)))
                  for (lo,hi),(a,b) in zip(box,cell,strict=True))
    return box,tag,rows,external


def cell_moment_labels(tag,cell,minimum_group=2):
    """Distinguish asymmetric distance intervals before averaging polynomial moments."""
    fixed=()
    for _ in range(3):
        best=None
        for orbit in edge_orbits(tag,fixed):
            counts=Counter(cell[e] for e in orbit)
            if len(counts)==1:
                continue
            e=min(orbit,key=lambda j:(counts[cell[j]],cell[j][1]-cell[j][0],j))
            group_size=len(moment_group(tag,(*fixed,e)))
            if group_size<minimum_group:
                continue
            score=(len(orbit)-counts[cell[e]],group_size,-e)
            if best is None or score>best[0]:
                best=score,e
        if best is None:
            break
        fixed=(*fixed,best[1])
    return fixed


def sextic_premises(instance,physical,cell,geometry,cover,paired,coloring=None,*,allow_ordered=True,axis_relabel=False):
    receipt={"coloring":physical if coloring is None else coloring}
    if axis_relabel and geometry and allow_ordered and exchangeable_axis(instance,physical,receipt["coloring"],cell):
        receipt["closest_axis_pair"]=True
        fixed=(census.edges(N).index((2,3)),)
    else:
        fixed=cell_moment_labels(receipt["coloring"],cell,minimum_group=2 if allow_ordered else 24)
    if fixed:
        receipt["fixed_edges"]=list(fixed)
    if geometry:
        kind=graph_cover_kind(physical) if physical else None
        if kind is not None:
            receipt["graph_cover"]=kind
        receipt["rank_budget"]=propose_shell_rank(cell)[0]
        receipt["face_support"]=True
        receipt["normal_forces"]=True
        receipt["packed_rank"]=True
    if cover is not None:
        occurrences=list(induced(N,physical,(7,)))
        codes={g for _,g,_ in occurrences}
        if cover[1] not in codes:
            print(f"physical graph {physical}: fragment {cover[1]} absent; available={sorted(codes)}",flush=True)
        else:
            caps=[F(read_json(p)["cap"]) for p in (ARCHIVES/"fragment_covers").glob(f"7_{cover[1]}_*.json.gz")]
            if caps:
                ceiling=next(fragment_ceiling(physical,g,edges) for _,g,edges in occurrences if g==cover[1])
                source_cap=min(caps,key=lambda c:(c<ceiling,abs(c-ceiling)))
                receipt["source_cap"]=str(source_cap)
                lower_caps=[c for c in caps if c<source_cap]
                if lower_caps:
                    receipt["lower_source_cap"]=str(max(lower_caps))
                if geometry:
                    path=ARCHIVES/"fragment_covers"/fragment_cover_name(cover[1],F(receipt["source_cap"]))
                    ranks=proposed_fragment_ranks(instance,path)
                    if ranks is not None:
                        receipt["fragment_ranks"]=ranks
            receipt["cover"]=list(cover)
            if paired:
                receipt["paired"]=True
    root_path=ARCHIVES/"root_bounds"/f"{physical}.json.gz"
    if (allow_ordered and "closest_axis_pair" not in receipt and geometry and physical and cell==sdp.initial_box(instance,physical) and root_path.is_file()
            and "curve_coefficients" in read_json(root_path)):
        receipt["ordered_force_root"]=True
        receipt["packed_force"]=True
    return receipt


def labeled_rank_floor(instance,tag,box,physical,row):
    support,order,fragments=radial_envelope_domain(instance,tag,box,physical,labeled=True)
    if support is None:
        require(row=={"empty":True},"unexpected labeled rank receipt")
        return None
    require(set(row)=={"dual"},"missing labeled rank dual")
    bound=radial_envelope_floor(support,order,fragments,row["dual"],(instance,tag,physical))
    require(bound>instance.U,"inconclusive labeled rank envelope")
    return bound


def sextic_leaf_value(instance,physical,cell,leaf,inherited_profile=None,*,audit_marginals=None):
    require(set(leaf) in ({"sextic_domain"},{"sextic_domain","rank_envelope"},{"sextic_domain","moment"},
                          {"sextic_domain","moment","farkas"}),"invalid sextic leaf")
    box,tag,rows,external=sextic_domain(instance,physical,cell,leaf["sextic_domain"],replay=True)
    if inherited_profile is not None:
        require("ordered_force_root" not in leaf["sextic_domain"],"duplicate ordered domain")
        external=inherited_profile
    if box is None:
        require(set(leaf)=={"sextic_domain"},"dual attached to empty embedded domain")
        return None
    if "rank_envelope" in leaf:
        return labeled_rank_floor(instance,tag,box,physical,leaf["rank_envelope"])
    axis_pair=leaf["sextic_domain"].get("closest_axis_pair",False)
    proof=leaf["moment"]
    require(proof["degree"]==6 and proof["mask"]==tag,"unexpected sparse moment domain")
    fixed=tuple(leaf["sextic_domain"].get("fixed_edges",()))
    require(fixed==tuple(proof.get("fixed_edges",())),"different receiving subgroup for fragment and moment rows")
    outer,mixture=mixed_orbit_domain(instance,tag,physical,box,fixed=fixed)
    for orbit,parts in zip(edge_orbits(tag,fixed),mixture,strict=True):
        require(sum(n for n,_,_ in parts)==len(orbit),"wrong sparse sextic orbit mass")
        if audit_marginals is not None:
            audit_marginals(outer[orbit[0]],parts)
    if "farkas" in leaf:
        require(leaf["farkas"] is True and colored_floor(instance,tag,outer,proof,mixture_mask=physical,
                    cell_box=box,paired_rows=rows,external_profile=external,axis_pair=axis_pair,zero_objective=True)>0,
                    "nonpositive sextic contradiction")
        return None
    return colored_floor(instance,tag,outer,proof,mixture_mask=physical,cell_box=box,paired_rows=rows,external_profile=external,axis_pair=axis_pair)



def sibling_moment(rows,cache,i):
    if not i:
        return None
    sibling=i+1 if i%2 else i-1
    if sibling in cache:
        return cache.pop(sibling)
    row=rows.get(str(sibling),{})
    return row.get("sparse_leaf",row).get("moment")


def remember_moment(cache,i,leaf):
    if leaf is not None and "moment" in leaf:
        if len(cache)>=16:
            cache.pop(next(iter(cache)))
        cache[i]=leaf["moment"]


def gram_ray_projection(template,kinds,blocks):
    """Map sibling factor directions to the receiving PSD triangles."""
    import numpy as np
    from scipy.sparse import csr_matrix
    def key(kind,basis):
        return json.dumps([kind,basis],separators=(",",":"))
    factors={}
    for block in template["squares"]:
        kind=block["kind"]
        if "axis" in block:
            kind=(kind,block["axis"])
        factors[key(kind,block["basis"])]=block["factors"]
    start=0
    data,indices,indptr=[],[],[0]
    for kind,(basis,norms) in zip(kinds,blocks,strict=True):
        size=len(basis)
        i,j=np.tril_indices(size)
        for factor in factors.get(key(kind,basis),()):
            v=np.asarray(factor,dtype=float)*norms
            norm=np.linalg.norm(v)
            if not norm or not np.isfinite(norm):
                continue
            v/=norm
            ray=v[i]*v[j]*np.where(i==j,1.,np.sqrt(2.))
            nz=np.flatnonzero(ray)
            data.extend(ray[nz])
            indices.extend(start+nz)
            indptr.append(len(data))
        start+=len(i)
    return csr_matrix((data,indices,indptr),shape=(len(indptr)-1,start))


def sextic_cell(setup,physical,cell,geometry,cover,paired,seconds,profile=None,coloring=None,
                inherited_profile=None,split_hint=None,axis_relabel=False,*,compact=False,block_size=None,
                moment_localizers=False,virial_localizers=False,rank_cuts=False,envelope=False,template=None):
    instance=instance_from_setup(setup)
    receipt=sextic_premises(instance,physical,cell,geometry,cover,paired,coloring,
                            allow_ordered=inherited_profile is None,axis_relabel=axis_relabel)
    fixed=tuple(receipt.get("fixed_edges",()))
    axis_pair=receipt.get("closest_axis_pair",False)
    box,tag,rows,external=sextic_domain(instance,physical,cell,receipt)
    if inherited_profile is not None:
        external=inherited_profile
    if box is None:
        return {"sextic_domain":receipt},None
    if envelope:
        exact=[]
        bound=propose_radial_envelope(instance,tag,box,physical,labeled=True,exact_floor=exact)
        if bound is not None:
            return {"sextic_domain":receipt,"rank_envelope":bound},exact[0] if exact else None
    outer,_=mixed_orbit_domain(instance,tag,physical,box,fixed=fixed)
    if profile is not None and physical:
        profile=select_fixed_profile(instance,physical,box,profile)
    if (template is not None and template["mask"]==tag and template["degree"]==6
            and tuple(template.get("fixed_edges",()))==fixed and template.get("physical_mask")==physical):
        try:
            value=colored_floor(instance,tag,outer,template,mixture_mask=physical,cell_box=box,
                                paired_rows=rows,external_profile=external,axis_pair=axis_pair)
        except ValueError:
            value=None  # The sibling may have different profile or order premises.
        if value is not None:
            print(f"colored {tag}: transferred exact_floor={float(value)}",flush=True)
            if value>instance.U:
                return {"sextic_domain":receipt,"moment":template},value
    status=[]
    proof=construct_colored_moment(setup,tag,outer,inductive=True,mixture_mask=physical,
                                   cell_box=box,sparse_sextic=True,axial=True,cell_fragments=True,paired_rows=rows,fixed=fixed,axis_pair=axis_pair,
                                   profile_name="force_curve_profile" if external is not None else profile,
                                   plane_harmonics=exchangeable_axis(instance,physical,tag,cell),
                                   secondary_profile=profile if external is not None else None,
                                   external_profile=external,seconds=seconds,block_size=block_size,
                                   compact=compact,moment_localizers=moment_localizers,virial_localizers=virial_localizers,
                                   rank_cuts=colored_rank_cuts(box) if rank_cuts else (),template=template,
                                   split_hint=split_hint,proposal_status=status)
    if proof is None:
        return None,None
    if status and status[0] in ("PrimalInfeasible","AlmostPrimalInfeasible"):
        margin=colored_floor(instance,tag,outer,proof,mixture_mask=physical,cell_box=box,
                             paired_rows=rows,external_profile=external,axis_pair=axis_pair,zero_objective=True)
        if margin>0:
            return {"sextic_domain":receipt,"moment":proof,"farkas":True},None
    floor=colored_floor(instance,tag,outer,proof,mixture_mask=physical,cell_box=box,paired_rows=rows,external_profile=external,axis_pair=axis_pair)
    return {"sextic_domain":receipt,"moment":proof},floor


def shell_tree_cases(setup,counts,masks,budget,seconds,bundle=False,*,force_seconds=None,shifted=False,topologies=None,profiles=False,colored=False,envelope=False,carry=False,
                     sparse_sextic=False,geometry=False,cover=None,paired=False,refine_sextic=False,fixed_partitions=False,
                     moment_options=None):
    instance=instance_from_setup(setup)
    base_dir=ARCHIVES/"shell_rank"
    directory=ARCHIVES/"shell_trees"
    directory.mkdir(exist_ok=True)
    def construct(tag,jobs):
        direct=base_dir/f"{tag}.json.gz"
        known=read_json(direct) if direct.is_file() else {}
        end=monotonic()+seconds
        for mask,box in jobs:
            path=directory/f"{tag}_{mask}.json.gz"
            if str(mask) in known or path.exists():
                continue
            if monotonic()>=end or stopping():
                break
            if sparse_sextic:
                physical=mask if tag.startswith("graph_") else 0
                profile=(f"shell_histogram_{mask}" if not physical else f"{physical}.moment_floor.json.gz")
                if not profiles or (physical and not (ARCHIVES/profile).is_file()):
                    profile=None
                if refine_sextic:
                    checkpoint=CHECKPOINTS/f"shell_tree_{tag}_{mask}.json.gz"
                    propose=partial(sextic_cell,setup,physical,geometry=geometry,cover=cover,paired=paired,
                                    seconds=force_seconds,profile=profile,coloring=mask,**(moment_options or {}))
                    nested=(partial(fixed_shell_subtree,setup,physical,mask,checkpoint,cover,paired,moment_options=moment_options)
                            if fixed_partitions else None)
                    tree=complete_shell_force_tree(instance,mask,box,checkpoint,budget,force_seconds,end,
                                                  physical,profiles,carry,moment_leaf=propose,fixed_partition=nested)
                    if tree is not None:
                        write_json(path,tree)
                    print(f"{tag} mask={mask} sextic_tree_closed={tree is not None}",flush=True)
                    continue
                leaf,floor=sextic_cell(setup,physical,box,geometry,cover,paired,force_seconds or 30,profile,coloring=mask,**(moment_options or {}))
                closed=leaf is not None and (floor is None or floor>UPPER)
                if closed:
                    write_json(path,leaf)
                elif physical and leaf is not None:
                    publish_graph_floor(physical,floor,{"rounds":0,"seven_floors":{},"nodes":{"0":leaf}})
                print(f"{tag} mask={mask} sparse_sextic_floor={None if floor is None else float(floor)} closed={closed}",flush=True)
                continue
            if envelope:
                physical=mask if tag.startswith("graph_") else 0
                proof=propose_radial_envelope(instance,mask,box,physical,profiles=profiles)
                if proof is not None:
                    write_json(path,{"rank_envelope":proof})
                print(f"{tag} mask={mask} envelope_closed={proof is not None}",flush=True)
                continue
            if colored:
                physical=mask if tag.startswith("graph_") else 0
                coloring=partition_tag(physical,box)
                outer,_=mixed_orbit_domain(instance,coloring,physical,box)
                name=None
                if profiles and not physical:
                    name=f"shell_histogram_{mask}"
                elif profiles and (ARCHIVES/f"{physical}.moment_floor.json.gz").is_file():
                    name=f"{physical}.moment_floor.json.gz"
                proof=construct_colored_moment(setup,coloring,outer,inductive=True,mixture_mask=physical,
                                               cell_box=box,axial=True,exterior=True,profile_name=name,
                                               rank_cuts=colored_rank_cuts(box),seconds=force_seconds or 30,
                                               block_size=(moment_options or {}).get("block_size"))
                if proof is not None:
                    value=colored_floor(instance,coloring,outer,proof,mixture_mask=physical,cell_box=box)
                    print(f"{tag} mask={mask} colored_root={float(value)}",flush=True)
                    if value>UPPER:
                        write_json(path,{"colored_cell":proof})
                continue
            if force_seconds is not None or shifted:
                tree=None
                if shifted:
                    proof,estimate=propose_shifted_shell_rank(box)
                    if estimate>float(UPPER) and shell_rank_floor(box,proof)>UPPER:
                        tree={"rank":proof}
                if tree is None and force_seconds is not None:
                    physical=mask if tag.startswith("graph_") else 0
                    if budget>1:
                        checkpoint=CHECKPOINTS/f"shell_tree_{tag}_{mask}.json.gz"
                        tree=complete_shell_force_tree(instance,mask,box,checkpoint,budget,force_seconds,end,physical,profiles,carry)
                    else:
                        proof=shell_force_root(instance,mask,box,force_seconds,physical=physical,profiles=profiles)
                        if proof is not None:
                            tree={"force_root":proof}
                if tree is not None and not path.exists():
                    write_json(path,tree)
                print(f"{tag} mask={mask} root_closed={tree is not None}",flush=True)
                continue
            checkpoint=CHECKPOINTS/f"shell_tree_{tag}_{mask}.json.gz"
            tree,made=shell_rank_tree(mask,box,budget,checkpoint,bundle)
            if tree is not None:
                write_json(path,tree)
            print(f"{tag} mask={mask} nodes={made} closed={tree is not None}",flush=True)
    if counts:
        graphs=census.burnside_census(N,max(counts))
        if topologies:
            selected=set(topologies)
            require(selected<={g for g,_ in graphs if g.bit_count() in counts},"unknown count topology")
            graphs=[row for row in graphs if row[0] in selected]
        for k in counts:
            construct(f"count_{k}",[(g,shell_box(instance,g)) for g,_ in graphs if g.bit_count()==k])
    for mask in masks or []:
        construct(f"graph_{mask}",[(mask,sdp.initial_box(instance,mask))])


def shell_rank_cases(setup, counts, masks):
    instance=instance_from_setup(setup)
    directory=ARCHIVES/"shell_rank"
    directory.mkdir(exist_ok=True)
    def construct(path,jobs):
        if path.exists():
            return
        records={}
        for mask,box in jobs:
            proof,estimate=propose_shell_rank(box)
            if estimate>float(UPPER):
                floor=shell_rank_floor(box,proof)
                if floor>UPPER:
                    records[str(mask)]=[proof,str(floor)]
        if records:
            write_json(path,records)
        print(f"{path.name}: rank exclusions {len(records)}/{len(jobs)}",flush=True)
    if counts:
        graphs=census.burnside_census(N,max(counts))
        for k in counts:
            construct(directory/f"count_{k}.json.gz",
                      [(g,shell_box(instance,g)) for g,_ in graphs if g.bit_count()==k])
    if masks:
        for mask in masks:
            construct(directory/f"graph_{mask}.json.gz",[(mask,sdp.initial_box(instance,mask))])


def physical_shell_box(instance,mask,outer):
    """Keep the physical weak mask fixed and mark only strong edges crossing the shell cut."""
    require(mask>0 and 0<=outer<1<<EDGE_COUNT and not mask&outer,"overlapping weak and outer-shell edges")
    root=sdp.initial_box(instance,mask)
    cut=diameter_intervals(instance)[0][1]
    return tuple(interval if mask>>e&1 else (cut,interval[1]) if outer>>e&1 else (interval[0],cut)
                 for e,interval in enumerate(root))


def physical_shell_orbits(mask,count):
    """Partition the marked strong-edge subsets under automorphisms of the physical weak graph."""
    strong=[e for e in range(EDGE_COUNT) if not mask>>e&1]
    group=loc._graph_actions(N,mask)
    remaining={sum(1<<e for e in subset) for subset in combinations(strong,count)}
    reps=[]
    for outer in sorted(remaining):
        if outer not in remaining:
            continue
        edges=[e for e in strong if outer>>e&1]
        orbit={sum(1<<action[e] for e in edges) for action in group}
        require(orbit<=remaining,"overlapping shell orbits")
        remaining-=orbit
        reps.append(outer)
    require(not remaining,"incomplete shell orbit enumeration")
    return reps


def physical_shell_scalar(instance,mask,count,h):
    strong=[e for e in range(EDGE_COUNT) if not mask>>e&1]
    require(type(count) is int and 0<=count<=len(strong) and type(h) is int,"invalid shell count or virial")
    box=physical_shell_box(instance,mask,sum(1<<e for e in strong[:count]))
    return sum(n*shell_quadratic_floor((a*SHELL_SCALE).__floor__(),(b*SHELL_SCALE).__ceil__(),0,0,0,h)
               for (a,b),n in Counter(box).items())


def physical_shell_cases(setup,masks,counts):
    inst=instance_from_setup(setup)
    directory=ARCHIVES/"physical_shells"
    directory.mkdir(exist_ok=True)
    for mask in masks:
        scalar=directory/f"{mask}.scalar.json.gz"
        if scalar.exists():
            closed=read_json(scalar)
        else:
            closed={}
            for k in range(EDGE_COUNT-mask.bit_count()+1):
                floor,h=max((physical_shell_scalar(inst,mask,k,h),h) for h in range(-1536,1,128))
                if floor>UPPER:
                    closed[str(k)]=[h,str(floor)]
            if closed:
                write_json(scalar,closed)
        for k in counts:
            if str(k) in closed:
                continue
            path=directory/f"{mask}.{k}.json.gz"
            if path.exists():
                continue
            reps=physical_shell_orbits(mask,k)
            rows={}
            for outer in reps:
                box=physical_shell_box(inst,mask,outer)
                proof,estimate=propose_shell_rank(box)
                if estimate>float(UPPER):
                    floor=shell_rank_floor(box,proof)
                    if floor>UPPER:
                        rows[str(outer)]=[proof,str(floor)]
            if rows:
                write_json(path,rows)
            print(f"weak={mask} outer_count={k} excluded={len(rows)}/{len(reps)}",flush=True)
        print(f"weak={mask} scalar_counts={sorted(map(int,closed))}",flush=True)


def diameter_histogram(inst,count):
    require(type(count) is int and 0<=count<=EDGE_COUNT,"invalid long-pair count")
    outer=colored_support(sdp.initial_box(inst,0))
    lo,hi=outer[0]
    cut=diameter_intervals(inst)[0][1]
    parts=[(n,a,b) for n,a,b in ((EDGE_COUNT-count,lo,cut),(count,cut,hi)) if n]
    return outer,[parts]


def subinterval_polynomial(coefficients,outer,inner):
    lo,hi=outer
    a,b=inner
    require(lo<=a<b<=hi,"marginal interval outside normalization")
    if inner==outer:
        return coefficients
    shift,stretch=(a-lo)/(hi-lo),(b-a)/(hi-lo)
    return [sum(c*comb(k,j)*shift**(k-j)*stretch**j for k,c in enumerate(coefficients) if k>=j)
            for j in range(len(coefficients))]


def slack_support(inst,mask,support,proof,floor):
    """Contract individual distances using unused slack in an orbit dual."""
    require(inst.n==N and floor<=UPPER and "physical_mask" not in proof and
            "long_pair_count" not in proof and "maximum_edge" not in proof,"unrelated marginal slack")
    orbits=edge_orbits(mask)
    box=colored_support(support)
    scale=proof["scale"]
    weights=list(map(len,orbits))
    taus=[F(len(o)*proof["virial"],scale) for o in orbits]
    subs=(inductive_moment_subsets(N,mask,mask,proof["inductive_subsets"])
          if "inductive_subsets" in proof else colored_subsets(mask))
    if "subsets" in proof:
        for multiplier,(counts,_) in zip(proof["subsets"],subs,strict=True):
            weights=[v-F(multiplier,scale)*n for v,n in zip(weights,counts,strict=True)]
    profiles=[dict(zip(sorted(set(box)),[tuple(map(F,p)) for p in row],strict=True)) for row in proof.get("profiles",())]
    for t,i,k,sign,centered,w in proof.get("marginal_force",()):
        _,coeff=marginal_force_row(box,i,k,profiles[t],sign,centered)
        for j,o in enumerate(orbits):
            taus[j]+=F(w,scale)*sum(coeff[e] for e in o)
    new=list(support)
    for orbit,raw,weight,tau in zip(orbits,proof["marginals"],weights,taus,strict=True):
        coefficients=[F(v,scale) for v in raw]
        lo,hi=box[orbit[0]]
        scalar=marginal_floor(lo,hi,coefficients,weight,tau)
        # The dual contains one orbit average of g. All its other terms
        # retain their verified lower bounds, and g >= scalar on every
        # edge. One physical edge therefore costs (g-scalar)/|orbit|.
        ceiling=scalar+len(orbit)*(UPPER-floor)
        bins=256
        def poly(cs,x):
            value=loc.ZERO
            for c in reversed(cs):
                value=value*x+c
            return value
        def at(x):
            q=Interval.rational(lo+(hi-lo)*x)
            return (weight*POTENTIAL.energy_interval(q)+tau*POTENTIAL.virial_interval(q)
                    -poly(coefficients,Interval.rational(x))).bounds()[0]
        second=[k*(k-1)*v for k,v in enumerate(coefficients) if k>=2]
        kept=[]
        previous=at(F(0))
        for j in range(bins):
            a,b=F(j,bins),F(j+1,bins)
            x=Interval.rational(a,b)
            q=lo+(hi-lo)*x
            r=q.sqrt()
            u=POTENTIAL.u_interval(q)
            w=u.square()
            tau2=(9*(4*w-u)/r+3*(u-2*w)*r.inverse_power(2)-(w-u)*r.inverse_power(3))/4
            curvature=(hi-lo)**2*(weight*POTENTIAL.radial_hessian_intervals(q)[-1]/4+tau*tau2)-poly(second,x)
            current=at(b)
            if min(previous,current)-max(F(0),curvature.bounds()[1])/(8*bins**2)<=ceiling:
                kept.append(j)
            previous=current
        if not kept:
            return None
        a=max(support[orbit[0]][0],lo+(hi-lo)*F(kept[0],bins))
        b=min(support[orbit[0]][1],lo+(hi-lo)*F(kept[-1]+1,bins))
        if a>=b:
            return None
        for e in orbit:
            new[e]=a,b
    return tuple(new)


def checked_cell_floor(inst,mask,box,cell,proof,*,inspect=None):
    def checked(support,dual):
        require("maximum_edge" not in dual and "order_products" not in dual,"unjustified maximum in a moment cell")
        if inspect is not None:
            inspect(support,dual)
        return colored_floor(inst,mask,support,dual,mean_cell=cell)
    if "slack_parent" not in proof:
        return checked(box,proof)
    require(set(proof)=={"slack_parent","inner"} and "slack_parent" not in proof["slack_parent"],
            "invalid marginal slack receipt")
    parent=proof["slack_parent"]
    value=checked(box,parent)
    inner=slack_support(inst,mask,box,parent,value)
    require(inner is not None and inner!=box,"missing marginal contraction")
    return checked(inner,proof["inner"])


def triangle_plane_tag(case):
    pairs=census.edges(N)
    triangle=sum(1<<pairs.index(e) for e in combinations((0,1,2),2))
    require(triangle==131 and type(case) is int and case in (3,4),"invalid weak-triangle plane case")
    distinguished=(6,7) if case==3 else (3,4,5,6)
    return triangle|sum(1<<pairs.index(e) for e in combinations(distinguished,2))


def triangle_plane_rows(box,case):
    triangle_plane_tag(case)
    volumes=tuple(combinations(range(1,N),3))
    # Anchor at vertex 0. The signs of (v1 x v2).vj distinguish sides
    # of the plane; their product is a cubic Gram minor in the distances.
    directions=((3,4,1),(6,7,1),(3,6,-1)) if case==3 else ((3,4,1),)
    for i,j,sign in directions:
        a=volumes.index((1,2,i))
        b=volumes.index((1,2,j))
        poly={m:F(-sign*c,(2*4096)**3) for m,c in exterior_kernel(box,"volume",a,b).items()}
        yield poly
        for e in range(EDGE_COUNT):
            code=moment_code((e,))
            yield polynomial_product(poly,{code:1})
            yield polynomial_product(poly,{0:1,code:-1})


def orbit_mean_cells(mask,support,count,power=1,*,size=N):
    require(type(count) is int and 2<=count<=16 and type(power) is int and 1<=power<=4,
            "invalid orbit mean partition")
    orbits=moment_geometry(size).edge_orbits(mask)
    orbit=min((o for o in orbits if mask>>o[0]&1),key=lambda o:(len(o),o)) if mask else orbits[0]
    lo,hi=support[orbit[0]]
    require(lo<hi and all(support[e]==(lo,hi) for e in orbit),"orbit mean support differs")
    limits=[lo+(hi-lo)*F(i,count)**power for i in range(count+1)]
    for a,b in zip(limits,limits[1:]):
        new=list(support)
        interval=max(lo,len(orbit)*a-(len(orbit)-1)*hi),min(hi,len(orbit)*b-(len(orbit)-1)*lo)
        for e in orbit:
            new[e]=interval
        yield tuple(new),(orbit,a,b)


def orbit_mean_polynomial(box,cell,kind):
    orbit,a,b=cell
    lo,hi=box[orbit[0]]
    require(all(box[e]==(lo,hi) for e in orbit),"mean polynomial not invariant")
    lower={0:lo-a,**{moment_code((e,)):(hi-lo)/len(orbit) for e in orbit}}
    upper={0:b-lo,**{moment_code((e,)):(lo-hi)/len(orbit) for e in orbit}}
    if kind=="orbit_mean_lower":
        return lower
    if kind=="orbit_mean_upper":
        return upper
    require(kind=="orbit_mean_window","unrecognized orbit mean localizer")
    return polynomial_product(lower,upper)


def moment_sample_grid(prior,orbits,box,subsets,*,samples=65):
    import numpy as np
    nodes=list(np.linspace(0,1,129 if prior is not None else samples))
    if prior is None:
        return np.asarray(nodes)
    scale=prior["scale"]
    masses=np.asarray(list(map(len,orbits)),dtype=float)
    if len(prior.get("subsets",()))==len(subsets):
        for raw,(counts,_) in zip(prior["subsets"],subsets,strict=True):
            masses-=(raw/scale)*np.asarray(counts)
    fine=np.linspace(0,1,4097)
    for orbit,mass,coeffs in zip(orbits,masses,prior["marginals"],strict=True):
        lo,hi=box[orbit[0]]
        r=np.sqrt(float(lo)+float(hi-lo)*fine)
        u=np.exp(3*(1-r))
        curve=mass*(u*u-2*u)+len(orbit)*(prior["virial"]/scale)*r*u*(u-1)
        curve-=np.polynomial.polynomial.polyval(fine,np.asarray(coeffs,dtype=float)/scale)
        minima=np.flatnonzero((curve[1:-1]<curve[:-2])&(curve[1:-1]<=curve[2:]))+1
        for i in minima:
            nodes.extend(fine[np.clip(i+np.asarray([-4,0,4]),0,len(fine)-1)])
    return np.unique(nodes)


def colored_profile_parts(instance, physical, orbits, cell, name,external_profile=None):
    """Keep the native marginal of each labeled edge when averaging a coarser coloring."""
    if name in ("ordered_force_root","force_curve_profile"):
        require(external_profile is not None,"ordered root budget outside its domain")
        floor,edges=external_profile
    else:
        floor,edges=scoped_native_profile(instance,physical,name,cell)
    cells=colored_support(cell)
    if name.startswith("shell_histogram_"):
        require(all(edges[e][0][0]<=a<=b<=edges[e][0][1] for e,(a,b) in enumerate(cells)),
                "colored cell crosses the inherited histogram boundary")
    parts=[]
    for orbit in orbits:
        counts=Counter()
        for e in orbit:
            domain,poly,w,t,minimum=edges[e]
            a,b=max(domain[0],cells[e][0]),min(domain[1],cells[e][1])
            require(a<b,"empty inherited colored interval")
            counts[a,b,domain,poly,w,t,minimum]+=1
        parts.append([(n,*key) for key,n in sorted(counts.items())])
    return floor,parts


def joint_profile_parts(instance,physical,orbits,cell,names,external):
    """Group labeled intervals by all their inherited marginal functions simultaneously."""
    if len(names)==1:
        floor,parts=colored_profile_parts(instance,physical,orbits,cell,names[0],external)
        return [floor],[[(mass,a,b,(tuple(data),)) for mass,a,b,*data in group] for group in parts]
    require(len(names)==2 and names[0]=="force_curve_profile" and names[1] not in
            ("force_curve_profile","ordered_force_root") and external is not None,
            "unrelated combination of marginal budgets")
    other=scoped_native_profile(instance,physical,names[1],cell)
    floors=[external[0],other[0]]
    cells=colored_support(cell)
    if names[1].startswith("shell_histogram_"):
        require(all(other[1][e][0][0]<=a<=b<=other[1][e][0][1] for e,(a,b) in enumerate(cells)),
                "joint marginal crosses the histogram boundary")
    parts=[]
    for orbit in orbits:
        counts=Counter()
        for e in orbit:
            profiles=external[1][e],other[1][e]
            a=max(cells[e][0],*(item[0][0] for item in profiles))
            b=min(cells[e][1],*(item[0][1] for item in profiles))
            require(a<b,"empty joint inherited interval")
            counts[a,b,profiles]+=1
        parts.append([(mass,*entry) for entry,mass in sorted(counts.items())])
    return floors,parts


def colored_marginal_split(primal,sections,samples,mixtures,orbits,outer,cell):
    """Split the labeled marginal with the largest between-bin variance."""
    import numpy as np
    best=None
    domains=colored_support(cell)
    for j,(section,unit,orbit) in enumerate(zip(sections,samples,orbits,strict=True)):
        lo,hi=outer[orbit[0]]
        parts=mixtures[j]
        width=len(unit)//len(parts)
        for k,(count,a,b) in enumerate(parts):
            local=slice(k*width,(k+1)*width)
            mass=np.maximum(0,primal[section][local])
            if mass.sum()<1.e-8:
                continue
            q=float(lo)+float(hi-lo)*unit[local]
            weight=np.cumsum(mass)/mass.sum()
            mean=np.cumsum(mass*q)/mass.sum()
            for index in np.flatnonzero((weight>.05)&(weight<.95)):
                left=mean[index]/weight[index]
                right=(mean[-1]-mean[index])/(1-weight[index])
                score=weight[index]*(1-weight[index])*(right-left)**2
                if best is not None and score<=best[0]:
                    continue
                # A split is an exhaustive geometric partition on the original
                # labeled cell, independent of the accuracy of these masses.
                midpoint=F(round((left+right)*2048),4096)
                for e in orbit:
                    if domains[e][0]<=a<b<=domains[e][1] and cell[e][0]<midpoint<cell[e][1]:
                        best=score,e,midpoint
                        break
    return None if best is None else best[1:]


@lru_cache(maxsize=4096)
def normalized_pair_minorant(a,b):
    """A quadratic lower support of the Morse energy in x=(q-a)/(b-a)."""
    if a<1<b:
        # (1-u)/(q-1) decreases; the endpoint gives a global squared-well minorant.
        ratio=((1-POTENTIAL.u_interval(Interval.rational(b)))/(b-1)).bounds()[0]
        c=max(F(0),ratio)**2
        c=F((c*4096).__floor__(),4096)
        slope=-2*c
    else:
        # Near a long contact the endpoint chord also captures its energy floor.
        fa,fb=(POTENTIAL.energy_interval(Interval.rational(q)).midpoint().bounds()[0] for q in (a,b))
        slope=F(round((fb-fa)/(b-a)*4096),4096)
        c=F(0)
    d=min(curve_piece_floor(a+(b-a)*F(i,4),a+(b-a)*F(i+1,4),(-slope,-c,F(-2),F(1),F(0),F(0)))
          for i in range(4))
    return (F((4096*d).__floor__(),4096)+slope*a+c*a*a,(slope+2*c*a)*(b-a),c*(b-a)**2)


def sublevel_energy_polynomial(instance,box,vertex):
    require(instance.n==N and instance.is_stationary and type(vertex) is int and -1<=vertex<N,
            "unrelated energy localizer")
    # E <= U also implies E(star) <= U-L7 at every labeled vertex.
    # Thus these polynomials stay nonnegative under every graph relabeling.
    h={0:instance.U-(LOWER[7] if vertex>=0 else 0)}
    for e,pair in enumerate(census.edges(N)):
        if vertex>=0 and vertex not in pair:
            continue
        a,b,c=normalized_pair_minorant(*box[e])
        mon=moment_code((e,))
        h[0]-=a
        h[mon]=-b
        h[2*mon]=-c
    return {k:v for k,v in h.items() if v}


def fragment_complement_polynomial(instance, box, orbits, fragment_row):
    """Use a simultaneous deletion energy floor as a pointwise localizer on E <= U."""
    counts, floor = fragment_row
    require(len(counts)==len(orbits) and all(type(n) is int and n>=0 for n in counts),
            "invalid fragment multiplicity")
    masses = [F(n,len(orbit)) for n,orbit in zip(counts,orbits,strict=True)]
    factor = max(masses)
    # The grouped deletion inequality is sum_e mass_e*V_e >= floor.
    # Subtract it from factor*E <= factor*U, leaving nonnegative weights.
    weights = {e:factor-m for orbit,m in zip(orbits,masses,strict=True) for e in orbit}
    poly = Counter({0:factor*instance.U-floor})
    for e,w in weights.items():
        if w:
            a,b,c = normalized_pair_minorant(*box[e])
            mon = moment_code((e,))
            poly[0] -= w*a
            poly[mon] -= w*b
            poly[2*mon] -= w*c
    return {k:v for k,v in poly.items() if v},weights


def sextic_template(mask, box, *, compact=False):
    """Rank equations and radial tensor Grams on selected five-vertex subclusters."""
    pairs=census.edges(N)
    def edge_key(e):
        return ((mask>>e)&1,box[e][1]-box[e][0],e)
    def clique_key(vertices):
        return sum((mask>>pairs.index(pair))&1 for pair in combinations((0,*vertices),2))
    minors=sorted(combinations(range(1,N),4),key=clique_key)
    ranks=[]
    for vertices in dict.fromkeys((*minors[:3],*minors[-2:])):
        edges=sorted((pairs.index(pair) for pair in combinations((0,*vertices),2)),key=edge_key)
        offsets=[(),(edges[0],),(edges[-1],),(edges[0],edges[0]),(edges[-1],edges[-1])]
        ranks.append((vertices,vertices,[()] if compact else offsets,0))
    # Cliques not containing atom zero have distinct rank equations. Prefer
    # narrow physical supports on the most strongly bound five-atom subsets.
    def local_key(vs):
        edges=[pairs.index(pair) for pair in combinations(vs,2)]
        return sum((mask>>e)&1 for e in edges),sum(box[e][1]-box[e][0] for e in edges)
    seen=set()
    for vs in (() if compact else sorted(combinations(range(1,N),5),key=local_key)):
        subset=tuple(pairs.index(pair) for pair in combinations(vs,2))
        signature=min(tuple(sorted(p[e] for e in subset)) for p in moment_group(mask))
        if signature in seen:
            continue
        seen.add(signature)
        ranks.append((vs[1:],vs[1:],[()],vs[0]))
        if len(seen)==3:
            break
    center=max(range(N),key=lambda v:sum((mask>>e)&1 for e,pair in enumerate(pairs) if v in pair))
    radial=[e for e,pair in enumerate(pairs) if center in pair]
    labels=[(e,k) for e in radial for k in ((-1,) if compact else (-1,e,e+EDGE_COUNT))]
    return ranks,labels


def clique_moment_square(labels,ids,ny):
    import numpy as np
    from scipy.sparse import csr_matrix
    codes=list(map(moment_code,labels))
    cols=[]
    values=[]
    for i,a in enumerate(codes):
        for j,b in enumerate(codes[:i+1]):
            cols.append(ids[a+b])
            values.append(-(1 if i==j else np.sqrt(2)))
    C=csr_matrix((values,cols,np.arange(len(cols)+1)),shape=(len(cols),ny))
    yield [[[key,1]] for key in codes],np.ones(len(codes)),C


def radial_tensor_square(box,labels,basis_ids,ny):
    import numpy as np
    rows=[]
    for j,(edge,power) in enumerate(labels):
        for i,(other,other_power) in enumerate(labels[:j+1]):
            v=np.zeros(ny)
            shift=harmonic_offset(power)+harmonic_offset(other_power)
            for m,c in harmonic_kernel(box,"tensor",edge,other).items():
                v[basis_ids[m+shift]]-=c/harmonic_scaling("tensor")
            rows.append(v*(1 if j==i else np.sqrt(2)))
    yield [[[[e,k],1]] for e,k in labels],np.ones(len(labels)),np.stack(rows)


CELL_LOCALIZERS=("edge_local_","order_local_","star_energy_local_","virial_local_")


def cell_localizer_polynomial(inst,box,name,params):
    """Rebuild the pointwise inequality on the orbit-invariant outer box."""
    require(isinstance(params,list) and params and type(params[0]) is int,"invalid cell localizer")
    e=params[0]
    if name==f"edge_local_{e}":
        require(len(params)==1 and 0<=e<EDGE_COUNT,"invalid normalized edge")
        k=moment_code((e,))
        return {k:1,2*k:-1}
    if name==f"star_energy_local_{e}":
        require(len(params)==1 and 0<=e<N,"invalid energy star")
        return sublevel_energy_polynomial(inst,box,e)
    if name.startswith("order_local_"):
        require(len(params)==2 and type(params[1]) is int,"invalid ordered pair")
        f=params[1]
        # A labeled order need not survive orbit averaging. Use only orders
        # true on the entire receiving orbit box, including its endpoints.
        require(name==f"order_local_{e}_{f}" and 0<=e<EDGE_COUNT and 0<=f<EDGE_COUNT
                and e!=f and box[e][0]>=box[f][1],"unproved orbit order")
        a,b=box[e]
        c,d=box[f]
        return {0:a-c,moment_code((e,)):b-a,moment_code((f,)):c-d}
    require(name==f"virial_local_{e}" and e in (-1,1) and len(params)==2 and inst.is_stationary,
            "invalid signed virial")
    domains=sorted(set(box))
    slopes=params[1]
    require(isinstance(slopes,list) and len(slopes)==len(domains) and
            all(isinstance(p,list) and len(p)==2 and all(type(v) is str for v in p) for p in slopes),
            "invalid rational virial slopes")
    coefficients={}
    for (lo,hi),pair in zip(domains,slopes,strict=True):
        b,a=map(F,pair)
        # p(x) - e*tau(q) >= minimum. Summing cancels the exact virial.
        minimum=marginal_floor(lo,hi,(F(0),-b,-a),F(0),F(-e))
        coefficients[lo,hi]=(-minimum,b,a)
    poly={0:F(0)}
    for edge,domain in enumerate(box):
        k=moment_code((edge,))
        c,poly[k],poly[2*k]=coefficients[domain]
        poly[0]+=c
    return poly


def cell_localizer_specs(box,orbits,energy,virial):
    edges=[o[0] for o in orbits]
    if energy:
        for e in edges:
            yield f"edge_local_{e}",[e]
        for v in range(N):
            yield f"star_energy_local_{v}",[v]
        for e in edges:
            for f in edges:
                if box[e][0]>=box[f][1]:
                    yield f"order_local_{e}_{f}",[e,f]
    if virial:
        import numpy as np
        x=np.linspace(0,1,65)
        slopes=[]
        for lo,hi in sorted(set(box)):
            radius=np.sqrt(float(lo)+float(hi-lo)*x)
            u=np.exp(float(RHO)*(1-radius))
            _,b,a=np.polynomial.polynomial.polyfit(x,radius*u*(u-1),2)
            slopes.append([F(round(w*(1<<18)),1<<18) for w in (b,a)])
        for sign in (-1,1):
            yield f"virial_local_{sign}",[sign,[[str(sign*c) for c in p] for p in slopes]]


def construct_colored_moment(case,mask,support,*,extended=False,maximum=False,
                            backend="clarabel",block_size=None,fragment=False,geometry_lifts=False,
                            inductive=False,packing=False,mean_cell=None,prior=None,exterior=False,axial=False,
                            mixture_mask=None,histogram=None,count_solver=None,plane_case=None,cell_box=None,seconds=75,profile_name=None,rank_cuts=(),split_hint=None,cell_fragments=False,
                            sparse_sextic=False,paired_rows=(),external_profile=None,proposal_status=None,fixed=(),axis_pair=False,secondary_profile=None,plane_harmonics=False,
                            compact=False,moment_localizers=False,virial_localizers=False,template=None):
    if count_solver is not None:
        require(type(histogram) is int and 0<histogram<EDGE_COUNT and prior is None,
                "only interior count cells share a proposal matrix")
        if count_solver:
            return count_solver[0](histogram)
    import clarabel
    import numpy as np
    from scipy.linalg import qr
    from scipy.sparse import csr_matrix,csc_matrix,eye,hstack,vstack
    inst=instance_from_setup(case)
    size=7 if fragment else N
    geometry=moment_geometry(size)
    edge_count=comb(size,2)
    require(not fragment or not maximum,"unsupported fragment diameter restriction")
    require(not geometry_lifts or (mask==0 and extended and not fragment),"geometric lifts need the full all-strong moments")
    require(not packing or (mask==0 and extended and not fragment),"spherical packing needs all-strong moments")
    require(not fixed or sparse_sextic,"fixed labels require a sparse labeled cell")
    orbits=edge_orbits(mask,fixed) if fixed else geometry.edge_orbits(mask)
    box=MomentBox(colored_support(support))
    require(not sparse_sextic or (size==N and mixture_mask is not None and not maximum
            and not geometry_lifts and not packing and not exterior),
            "sparse sextic requires a labeled physical cell")
    require(template is None or (mixture_mask is not None and cell_box is not None and backend=="clarabel"),
            "Gram transfer needs a labeled colored cell")
    require(sparse_sextic or not (compact or moment_localizers or virial_localizers),
            "sparse moment options need a sextic cell")
    extended=extended or sparse_sextic
    ids,reps=moment_orbits(mask,6,fixed) if fixed else geometry.moment_orbits(mask,6 if extended else 4)
    representatives=list(combinations(range(1,size),4))
    if mask==0 and not fragment:
        representatives=[(1,2,3,4),(1,2,3,5),(1,2,5,6),(1,5,6,7)]
    if sparse_sextic:
        rank_specs,radial_labels=sextic_template(mask,box,compact=compact)
        # In compact mode keep cubic powers in univariate blocks only.
        mons=[()]+[(e,)*power for e in range(edge_count) for power in ((1,2) if compact else (1,2,3))]
    else:
        mons=[a for k in range(3) for a in combinations_with_replacement(range(edge_count),k)]
        if extended:
            mons += [a for a in combinations_with_replacement(range(edge_count),3) if mask==0 or len(set(a))<=2]
        offsets=[()]
        if extended:
            offsets.extend((e,) for e in range(edge_count))
            offsets.extend(combinations_with_replacement(range(edge_count),2) if mask==0 else
                           ((e,e) for e in range(edge_count)))
        rank_specs=[(rows,cols,offsets,0) for i,rows in enumerate(representatives)
                    for cols in ([representatives[0]] if mask==0 and not fragment else representatives[:i+1])]
    active={ids[moment_code(a)+moment_code(b)] for i,a in enumerate(mons) for b in mons[:i+1]}
    if sparse_sextic:
        pairs=census.edges(N)
        cliques=[]
        if compact:
            cliques.extend([(),(o[0],),(o[0],)*2,(o[0],)*3] for o in orbits)
            active.update(ids[k*moment_code((o[0],))] for o in orbits for k in (5,6))
        for vertices,_,_,anchor in (rank_specs[:1] if compact else (rank_specs[0],rank_specs[-1])):
            edges=([e for e,_ in radial_labels] if compact else
                   [pairs.index(p) for p in combinations((anchor,*vertices),2)])
            labels=[a for k in range(3) for a in combinations_with_replacement(edges,k)]
            cliques.append(labels)
            codes=list(map(moment_code,labels))
            active.update(ids[a+b] for i,a in enumerate(codes) for b in codes[:i+1])
        # The six remaining positions project to a plane about a long axis.
        # Retain its existing traceless tensor Gram on this sparse basis.
        plane_axis=max(range(edge_count),key=lambda e:(box[e][0],box[e][1],-e))
        plane_vertices=[(v,-1) for v in range(size) if v not in pairs[plane_axis]]
        plane_blocks={"plane_tensor":plane_vertices}
        if plane_harmonics:
            a,b=pairs[plane_axis]
            plane_blocks["plane_tensor"]=[*plane_vertices,*((v,pairs.index(tuple(sorted((u,v)))))
                                          for v,_ in plane_vertices for u in (a,b))]
            plane_blocks["plane_harmonic3"]=plane_vertices
        for rows,cols,offsets,anchor in rank_specs:
            poly=(colored_minor(box,rows,cols,anchor) if anchor else geometry.colored_minor(box,rows,cols))
            active.update(ids[m+moment_code(x)] for m in poly for x in offsets)
        for kind,labels in list(plane_blocks.items()):
            needed={ids[m+harmonic_offset(e)+harmonic_offset(f)]
                    for j,(v,e) in enumerate(labels) for w,f in labels[:j+1]
                    for m in exterior_kernel(box,kind,v,w,plane_axis)}
            if compact and not needed<=active:
                del plane_blocks[kind]
            else:
                active.update(needed)
        # Localize the energy ceiling with squares of radial monomials.
        # The star at the most weakly connected vertex has the least energy slack.
        center=max(range(N),key=lambda v:sum((mixture_mask>>e)&1 for e,pair in enumerate(pairs) if v in pair))
        radial=[e for e,pair in enumerate(pairs) if center in pair]
        energy_blocks=[]
        for vertex,powers in (() if compact else ((center,(1,2)),(-1,(1,)))):
            poly=sublevel_energy_polynomial(inst,box,vertex)
            codes=[0]+[k*moment_code((e,)) for e in radial for k in powers]
            active.update(ids[a+b+m] for i,a in enumerate(codes) for b in codes[:i+1] for m in poly)
            energy_blocks.append((f"sublevel_energy_{vertex}",vertex,poly,codes))
        complements=[]
        pair_minima=[POTENTIAL.energy_range(*domain)[0] for domain in box]
        for index,source in enumerate(() if compact else paired_rows):
            poly,weights=fragment_complement_polynomial(inst,box,orbits,source)
            total=sum(weights.values())
            if total:
                counts,floor=source
                factor=max(F(n,len(o)) for n,o in zip(counts,orbits,strict=True))
                spare=factor*inst.U-floor-sum(w*pair_minima[e] for e,w in weights.items())
                complements.append((spare/total,index,poly,weights))
        selected=set()
        for _,index,poly,weights in sorted(complements,key=lambda item:item[:2]):
            scale=max(weights.values())
            direction=tuple(weights[e]/scale for e in range(edge_count))
            if direction in selected:
                continue
            selected.add(direction)
            edges=sorted((e for e,w in weights.items() if w),key=lambda e:(-weights[e],e))[:7]
            codes=[0,*(moment_code((e,)) for e in edges)]
            active.update(ids[a+b+m] for i,a in enumerate(codes) for b in codes[:i+1] for m in poly)
            energy_blocks.append((f"fragment_complement_{index}",index,poly,codes))
            if len(selected)==2:
                break
        if axis_pair:
            require(mask==1 and mixture_mask in (0,1) and tuple(fixed)==(pairs.index((2,3)),),
                    "axial pair lost its stabilizer")
            codes=[0,moment_code((0,)),moment_code(fixed)]
            for index,poly in enumerate(closest_axis_polynomials(box)):
                active.update(ids[a+b+m] for i,a in enumerate(codes) for b in codes[:i+1] for m in poly)
                energy_blocks.append((f"closest_axis_{index}",index,poly,codes))
        if axial:
            # q_e^k times any other squared distance supplies both the ordinary
            # projected force polynomial and its centered virial variant.
            active.update(ids[k*moment_code((e,))+moment_code((f,))]
                          for e,f in product(range(edge_count),repeat=2) for k in range(5))
        for (e,k),(f,l) in combinations_with_replacement(radial_labels,2):
            shift=harmonic_offset(k)+harmonic_offset(l)
            active.update(ids[m+shift] for m in harmonic_kernel(box,"tensor",e,f))
    active=sorted(active)
    columns={k:i for i,k in enumerate(active)}
    ny=len(active)
    basis_ids={k:columns[i] for k,i in ids.items() if i in columns}
    physical_mask=0 if maximum else mask
    mixture=None
    if mixture_mask is not None:
        require(inductive and not fragment and not maximum and mean_cell is None,"invalid mixed orbit request")
        outer,mixture=mixed_orbit_domain(inst,mask,mixture_mask,cell_box,fixed=fixed)
        require(outer==box,"mixed orbit normalization differs")
        seven=selected_seven_floors(mixture_mask)
        subsets=mixed_orbit_subsets(mask,mixture_mask,seven,cell_box if cell_fragments else None,fixed=fixed)
    elif inductive:
        seven=selected_seven_floors(physical_mask) if not fragment else {}
        subsets=inductive_moment_subsets(size,mask,physical_mask,seven)
    else:
        subsets=geometry.colored_subsets(mask) if fragment else colored_subsets(mask,physical_mask)
    if histogram is not None:
        require(mask==0 and not fragment and not maximum and mixture_mask is None and mean_cell is None,
                "unrelated all-strong histogram")
        outer,mixture=diameter_histogram(inst,histogram)
        require(outer==box,"all-strong histogram support differs")
    profile_parts=None
    profile_names=[name for name in (profile_name,secondary_profile) if name is not None]
    if profile_names:
        require(mixture_mask is not None and cell_box is not None,"missing inherited colored cell")
        profile_floors,profile_parts=joint_profile_parts(inst,mixture_mask,orbits,cell_box,profile_names,external_profile)
        mixture=[[(n,a,b) for n,a,b,_ in parts] for parts in profile_parts]
    samples_per_part=33 if compact else 65
    if compact and ny<=1100:
        # Reserve room for every labeled marginal. An odd grid retains the
        # midpoint and both endpoints even when all 28 domains are distinct.
        room=(1800-ny)//max(1,sum(map(len,mixture)))
        samples_per_part=max(3,min(samples_per_part,room-(room%2==0) if room>0 else 3))
    grid=moment_sample_grid(prior,orbits,box,subsets,samples=samples_per_part)
    n=ny
    sections=[]
    samples=[]
    proportions=[]
    for j,orbit in enumerate(orbits):
        start=n
        curves=[]
        lo,hi=box[orbit[0]]
        parts=mixture[j] if mixture else [(len(orbit),lo,hi)]
        for k,(mass,a,b) in enumerate(parts):
            curves.append(float((a-lo)/(hi-lo))+float((b-a)/(hi-lo))*grid)
            if k+1<len(parts):
                proportions.append((slice(n,n+len(grid)),F(mass,len(orbit))))
            n+=len(grid)
        sections.append(slice(start,n))
        samples.append(np.concatenate(curves))
    def vector(poly,offset=0):
        v=defaultdict(int)
        for k,c in poly.items():
            i=basis_ids.get(k+offset)
            if i is None:
                return None
            v[i]+=c
        return {i:c for i,c in v.items() if c}
    def sparse(row):
        return csr_matrix(([float(v) for v in row.values()],([0]*len(row),list(row))),shape=(1,n))
    E,A,boxes,ranks=[],[],[],[]
    seen=set()
    for idx in active:
        a=reps[idx]
        for bits in range(1<<len(a)):
            if compact and len(a)>2 and bits not in (0,(1<<len(a))-1):
                continue
            if len(a)>4 and 1<bits.bit_count()<len(a)-1:
                continue
            pos=tuple(e for i,e in enumerate(a) if bits>>i&1)
            neg=tuple(e for i,e in enumerate(a) if not bits>>i&1)
            row=vector(moment_box_product(pos,neg))
            if not row:
                continue
            mark=tuple(sorted(row.items()))
            if mark not in seen:
                seen.add(mark)
                A.append(-sparse(row))
                boxes.append((pos,neg))
    nboxes=len(A)
    forces=[]
    profiles=[]
    if (axial or (extended and not sparse_sextic)) and not fragment:
        force_degrees=(3,4) if sparse_sextic else (4,5) if extended else (2,3)
        for degree_force in force_degrees:
            profile={}
            for lo,hi in sorted(set(box)):
                from numpy.polynomial import Chebyshev,Polynomial
                def fun(x):
                    r=np.sqrt(float(lo)+float(hi-lo)*x)
                    u=np.exp(3*(1-r))
                    return u*(u-1)/r
                coeff=Chebyshev.interpolate(fun,degree_force,domain=[0,1]).convert(kind=Polynomial).coef
                profile[lo,hi]=tuple(F(round(v*2**24),2**24) for v in coeff)
            profiles.append(profile)
            seen_force=set()
            classes=colored_classes(mask)
            group=(moment_vertex_group(mask,fixed) if fixed else
                   [p for p in permutations(range(N)) if all(p[i] in g for g in classes for i in g)])
            for i in range(N):
                for k in range(N):
                    if i==k or (i,k)!=min((p[i],p[k]) for p in group):
                        continue
                    poly,error=approximate_force(box,i,k,profile)
                    for e in range(-1,EDGE_COUNT if degree_force==force_degrees[0] else 0):
                        for negative in range(1+(e>=0)):
                            for sign in (-1,1):
                                terms=force_product_row(poly,error,sign,e,negative)
                                row=vector(terms)
                                if row:
                                    mark=tuple(sorted(row.items()))
                                    if mark not in seen_force:
                                        seen_force.add(mark)
                                        A.append(sparse(row))
                                        forces.append((len(profiles)-1,i,k,sign,e,negative))
    # The anchor Gram of the differences from vertex zero has rank at most three.
    # Rank equations can be multiplied by arbitrary distance monomials.
    seen.clear()
    for rows,cols,offsets,anchor in rank_specs:
        poly=(colored_minor(box,rows,cols,anchor) if anchor else geometry.colored_minor(box,rows,cols))
        for x in offsets:
            row=vector(poly,moment_code(x))
            if not row:
                continue
            norm=max(abs(c) for c in row.values())
            mark=tuple(sorted((i,round(c/norm,10)) for i,c in row.items()))
            if mark not in seen:
                seen.add(mark)
                ranks.append((rows,cols,x,norm,anchor))
                E.append(sparse({i:c/norm for i,c in row.items()}))
    if E:
        _,R,piv=qr(vstack(E)[:,:ny].toarray().T,mode="economic",pivoting=True)
        keep=piv[:np.count_nonzero(abs(R.diagonal())>1.e-9)]
        ranks=[ranks[i] for i in keep]
        E=[E[i] for i in keep]
    E.append(sparse({basis_ids[0]:1}))
    rhs0=len(ranks)
    obj=np.zeros(n)
    vir=np.zeros(n)
    degree=6 if extended else 4
    for index,orbit in enumerate(orbits):
        e=orbit[0]
        lo,hi=box[e]
        segment=sections[index]
        sample=samples[index]
        for k in range(degree+1):
            row=np.zeros(n)
            row[basis_ids[k*moment_code([e])]]=1
            row[segment]=-sample**k
            E.append(csr_matrix(row))
        rad=np.sqrt(float(lo)+float(hi-lo)*sample)
        u=np.exp(3*(1-rad))
        obj[segment]=len(orbit)*(u*u-2*u)
        vir[segment]=len(orbit)*rad*u*(u-1)
    order_specs=[]
    order_start=len(A)
    if maximum:
        require(mask==1,"distinguished maximum must be the first edge")
        seen_order=set()
        for orbit in orbits:
            e=orbit[0]
            if e==0:
                continue
            for f in range(EDGE_COUNT):
                for pos,neg in (((),()),((f,),()),((),(f,)),((e,f),()),((0,f),()),
                                ((f,),(e,)),((f,),(0,)),((),(f,e)),((),(f,0))):
                    row=vector(maximum_edge_row(box,e,pos,neg))
                    key=tuple(sorted(row.items()))
                    if row and key not in seen_order:
                        seen_order.add(key)
                        A.append(sparse(row))
                        order_specs.append((e,pos,neg))
    plane_start=len(A)
    plane_count=0
    if plane_case is not None:
        require(mixture_mask==131 and mask==triangle_plane_tag(plane_case),"unrelated plane support")
        for poly in triangle_plane_rows(box,plane_case):
            A.append(sparse(vector(poly)))
            plane_count+=1
    marginal_force_start=len(A)
    marginal_forces=[]
    if axial:
        for i in range(N):
            for k in range(N):
                if i==k or (i,k)!=min((p[i],p[k]) for p in group):
                    continue
                for t,profile in enumerate(profiles):
                    for centered in (False,True):
                        for sign in (-1,1):
                            poly,coeff=marginal_force_row(box,i,k,profile,sign,centered)
                            row=sparse(vector(poly)).toarray()[0]
                            for j,orbit in enumerate(orbits):
                                segment=sections[j]
                                row[segment]+=float(sum(coeff[e] for e in orbit)/len(orbit))*vir[segment]
                            A.append(csr_matrix(row))
                            marginal_forces.append([t,i,k,sign,centered])
    ceiling_index=len(A)
    if sparse_sextic:
        # Every measure proposed for this cell lies on the physical E <= U
        # sublevel. Keep its actual marginal energy in the numerical model.
        row=obj.copy()
        row[0]-=float(inst.U)
        A.append(csr_matrix(row))
    profile_index=len(A)
    for j in range(len(profile_names)):
        row=-obj.copy()
        row[0]+=float(profile_floors[j])
        for orbit,parts,segment in zip(orbits,profile_parts,sections,strict=True):
            start=segment.start
            for _,a,b,profiles_at_edge in parts:
                domain,p,w,t,minimum=profiles_at_edge[j]
                section=slice(start,start+len(grid))
                q=float(a)+float(b-a)*grid
                x=(q-float(domain[0]))/float(domain[1]-domain[0])
                row[section]+=(float(w)*obj[section]+float(t)*vir[section]
                               -len(orbit)*(np.polynomial.polynomial.polyval(x,list(map(float,p)))+float(minimum)))
                start=section.stop
        A.append(csr_matrix(row))
    for counts,floor in (*subsets,*paired_rows):
        row=np.zeros(n)
        row[0]=float(floor)
        for j,(orbit,count) in enumerate(zip(orbits,counts)):
            section=sections[j]
            row[section]=-count*obj[section]/len(orbit)
        A.append(csr_matrix(row))
    mass_start=len(E)
    for section,_ in proportions:
        row=np.zeros(n)
        row[section]=1
        E.append(csr_matrix(row))
    if not fragment:
        E.append(csr_matrix(vir))
    rhs=np.zeros(len(E))
    rhs[rhs0]=1
    for k,(_,fraction) in enumerate(proportions):
        rhs[mass_start+k]=float(fraction)
    mats=[vstack(E),vstack(A),eye(n),-eye(n)]
    right=[rhs,np.zeros(len(A)),np.ones(n),np.zeros(n)]
    cones=[clarabel.ZeroConeT(len(E)),clarabel.NonnegativeConeT(len(A)+2*n)]
    blocks=[]
    kinds=[]
    if compact:
        cap=block_size or (72 if ny<=1100 else 35)
    else:
        cap=block_size or (24 if sparse_sextic else 64 if mask==0 else 20)
    def add_blocks(kind,source,block_cap=cap):
        for raw in source:
            for basis,norms,C in principal_blocks(*raw,block_cap):
                mats.append(hstack([csr_matrix(C),csr_matrix((C.shape[0],n-ny))]))
                right.append(np.zeros(C.shape[0]))
                cones.append(clarabel.PSDTriangleConeT(len(basis)))
                blocks.append((basis,norms))
                kinds.append(kind)
    block_args={} if fragment else {"block_cap":cap}
    add_blocks("scalar",geometry.young_squares(basis_ids,mons,geometry.colored_classes(mask),ny,
                                               geometry.singleton_involution(mask),**block_args))
    localizer_data = {}
    if sparse_sextic:
        for kind,labels in plane_blocks.items():
            add_blocks((kind,plane_axis),exterior_squares(box,kind,basis_ids,ny,degree,axis=plane_axis,labels=labels))
        for key,index,poly,codes in energy_blocks:
            localizer_data[key]=[index]
            add_blocks(key,support_square_block(poly,basis_ids,ny,codes=codes))
    for name,params in cell_localizer_specs(box,orbits,moment_localizers,virial_localizers):
        localizer_data[name]=params
        poly=cell_localizer_polynomial(inst,box,name,params)
        for orbit in orbits:
            add_blocks(name,support_square_block(poly,basis_ids,ny,codes=[0,moment_code((orbit[0],))]))
    for j,cut in enumerate(rank_cuts):
        key=f"clique_rank_distance_{j}"
        localizer_data[key]=cut
        poly=colored_rank_polynomial(box,cut)
        if sparse_sextic:
            for orbit in orbits:
                add_blocks(key,support_square_block(poly,basis_ids,ny,codes=[0,moment_code((orbit[0],))]))
        else:
            add_blocks(key,support_square_block(poly,basis_ids,ny))
    if exterior and not (mask==0 and extended and not fragment):
        for kind in ("area","volume","harmonic3"):
            add_blocks(kind,exterior_squares(box,kind,basis_ids,ny,degree))
    if exterior:
        pairs = census.edges(size)
        # A linear multiplier on a directed edge couples its length and
        # direction. Each star gives an oriented vector Gram before averaging.
        for vertex in range(size):
            labels = [(e,power) for e,pair in enumerate(pairs) if vertex in pair for power in (-1,e)]
            add_blocks("direction",exterior_squares(box,"direction",basis_ids,ny,degree,labels=labels))
        for orbit in orbits:
            axis = orbit[0]
            vertices = [(v,-1) for v in range(size) if v not in pairs[axis]]
            add_blocks(("plane_tensor",axis),exterior_squares(
                box,"plane_tensor",basis_ids,ny,degree,axis=axis,labels=vertices))
    if mean_cell is not None:
        require(not maximum,"invalid mean partition domain")
        for key in ("orbit_mean_lower","orbit_mean_upper","orbit_mean_window"):
            localizer_data[key]=[]
            add_blocks(key,support_square_block(orbit_mean_polynomial(box,mean_cell,key),basis_ids,ny,edge_count))
    if mask == 0 and extended and not fragment and not sparse_sextic:
        for kind in EXTERIOR_KINDS:
            add_blocks(kind,exterior_squares(box,kind,basis_ids,ny))
        for data in proposed_localizers(box):
            kind = data[0]
            localizer_data[kind] = list(data[1])
            add_blocks(kind,support_square_block(support_polynomial(box,data),basis_ids,ny))
        for kind in ("edge_x","edge_one_minus_x","edge_x_one_minus_x"):
            add_blocks(kind,localizing_squares(basis_ids,ny,kind))
        if geometry_lifts:
            for family,params,blocks_source in geometry_square_blocks(box,basis_ids,ny):
                key=family if not params else family+"_"+''.join(map(str,params))
                localizer_data[key]=list(params)
                add_blocks(key,blocks_source)
        if packing:
            for t in (F(7,2),F(4),F(9,2),F(5),F(11,2),F(6)):
                key="spherical_average_"+str(t)
                localizer_data[key]=[]
                add_blocks(key,support_square_block(support_polynomial(box,(key,())),basis_ids,ny))
    if sparse_sextic:
        for j,labels in enumerate(cliques):
            add_blocks("scalar",clique_moment_square(labels,basis_ids,ny),len(labels) if j==1 and not compact and block_size is None else cap)
        add_blocks("tensor",radial_tensor_square(box,radial_labels,basis_ids,ny))
    else:
        for kind in ("center","tensor","harmonic4"):
            add_blocks(kind,geometry.harmonic_squares(mask,box,kind,basis_ids,ny,extended,**block_args))
    mat=vstack(mats,format="csc")
    print(f"colored {mask}: {ny} moments, {len(ranks)} rank rows, {mat.shape}, nnz={mat.nnz}",flush=True)
    def solve_matrix(current_count):
        # For interior histogram counts only the prescribed mass changes.
        # Gram blocks, quadrature nodes and every polynomial row stay fixed.
        if current_count is not None and 0<current_count<EDGE_COUNT:
            require(len(proportions)==1,"unexpected histogram mass layout")
            rhs[mass_start]=(EDGE_COUNT-current_count)/EDGE_COUNT
        settings=clarabel.DefaultSettings()
        settings.verbose=False
        settings.max_threads=1
        settings.time_limit=seconds
        if template is not None:
            # Reuse directions only. All row coefficients, order premises
            # and dual recovery are those of the receiving cell.
            projection=gram_ray_projection(template,kinds,blocks)
            if projection.shape[0]:
                start=len(E)+len(A)+2*n
                lp=vstack([mat[:start],projection@mat[start:]],format="csc")
                rhs_lp=np.concatenate([rhs,np.zeros(lp.shape[0]-len(E))])
                rhs_lp[len(E)+len(A):len(E)+len(A)+n]=1.
                lp_cones=[clarabel.ZeroConeT(len(E)),clarabel.NonnegativeConeT(lp.shape[0]-len(E))]
                settings.time_limit=min(seconds/4,3.)
                proposal=clarabel.DefaultSolver(csc_matrix((n,n)),obj,lp,rhs_lp,lp_cones,settings).solve()
                settings.time_limit=max(.01,seconds-proposal.solve_time)
                print(f"colored {mask}: ray LP {lp.shape} nnz={lp.nnz} {proposal.status}",flush=True)
                if (str(proposal.status) in ("Solved","AlmostSolved") and np.all(np.isfinite(proposal.z))
                        and proposal.obj_val_dual>float(inst.U)):
                    z=np.asarray(proposal.z)
                    trial=recover(np.r_[z[:start],projection.T@np.maximum(z[start:],0.)])
                    value=colored_floor(inst,mask,box,trial,mixture_mask=mixture_mask,cell_box=cell_box,
                                        paired_rows=paired_rows,external_profile=external_profile,axis_pair=axis_pair)
                    print(f"colored {mask}: ray exact_floor={float(value)}",flush=True)
                    if value>inst.U:
                        if proposal_status is not None:
                            proposal_status.append("RayLP")
                        return trial
        if backend == "dsdp":
            from run_morse7_rho3 import dsdp_moments
            status,objective,z=dsdp_moments(mat,np.concatenate(right),obj,len(E),len(E)+len(A)+2*n,blocks)
        else:
            require(backend=="clarabel","unknown moment solver")
            result=clarabel.DefaultSolver(csc_matrix((n,n)),obj,mat,np.concatenate(right),cones,settings).solve()
            status,objective,z=result.status,result.obj_val_dual,result.z
            if split_hint is not None and mixture is not None and result.x is not None:
                hint=colored_marginal_split(np.asarray(result.x),sections,samples,mixture,orbits,box,cell_box)
                if hint is not None:
                    split_hint.extend(hint)
        print(f"colored {mask}: {status}, dual={objective}",flush=True)
        if proposal_status is not None:
            proposal_status.append(str(status))
        if (objective is None and not sparse_sextic) or z is None or not np.all(np.isfinite(z)):
            return None
        return recover(z)

    def recover(z):
        scale=1<<46
        record=dict(mask=mask, scale=scale,box=[],rank=[],squares=[],marginals=[],
                    virial=0 if fragment else round(z[len(E)-1]*scale),degree=degree)
        if fixed:
            record["fixed_edges"]=list(fixed)
        if inductive:
            record["inductive_subsets"]=seven
        if mixture_mask is not None:
            record["physical_mask"]=mixture_mask
            if cell_fragments:
                record["cell_fragment_costs"]=True
        if sparse_sextic:
            weight=round(max(0,z[len(E)+ceiling_index])*scale)
            if weight:
                record["energy_cap_weight"]=weight
        if profile_parts is not None:
            budgets=[[name,round(max(0,z[len(E)+profile_index+j])*scale)] for j,name in enumerate(profile_names)]
            if len(budgets)==1:
                record["native_budget"]=budgets[0]
            else:
                record["native_budgets"]=budgets
        if histogram is not None:
            record["long_pair_count"]=current_count
        if plane_case is not None:
            record["plane_case"]=plane_case
            record["plane_weights"]=[round(max(0,v)*scale) for v in z[len(E)+plane_start:len(E)+plane_start+plane_count]]
        for orbit_index in range(len(orbits)):
            start=len(ranks)+1+orbit_index*(degree+1)
            record["marginals"].append([round(t*scale) for t in z[start:start+degree+1]])
        for (rows,cols,x,norm,anchor),v in zip(ranks,z):
            weight=round(v/norm*4096**4*scale)
            if weight:
                if anchor:
                    record.setdefault("clique_rank",[]).append([anchor,rows,cols,x,weight])
                else:
                    record["rank"].append([rows,cols,x,weight])
        for (pos,neg),v in zip(boxes,z[len(E):]):
            weight=round(max(0,v)*scale)
            if weight:
                record["box"].append([pos,neg,weight])
        if maximum:
            record["maximum_edge"] = True
            record["order_products"] = [[e,pos,neg,weight] for (e,pos,neg),v in
                                        zip(order_specs,z[len(E)+order_start:])
                                        if (weight:=round(max(0,v)*scale))>0]
        record["localizers"] = localizer_data
        record["profiles"]=[[[str(v) for v in p[b]] for b in sorted(set(box))] for p in profiles]
        if marginal_forces:
            record["marginal_force"]=[[*spec,w] for spec,v in zip(marginal_forces,z[len(E)+marginal_force_start:])
                                      if (w:=round(max(0,v)*scale))>0]
        record["force"]=[]
        for spec,zv in zip(forces,z[len(E)+nboxes:]):
            weight=round(max(0,zv)*scale)
            if weight:
                record["force"].append([*spec,weight])
        start=len(E)+len(A)-len(paired_rows)-len(subsets)
        record["subsets"]=[round(max(0,v)*scale) for v in z[start:start+len(subsets)]]
        if paired_rows:
            record["paired_weights"]=[round(max(0,v)*scale) for v in z[start+len(subsets):len(E)+len(A)]]
        idx=len(E)+len(A)+2*n
        for kind,(basis,norms) in zip(kinds,blocks):
            size=len(basis)
            Z=np.zeros((size,size))
            for i in range(size):
                for j in range(i+1):
                    Z[i,j]=Z[j,i]=z[idx]/(1 if i==j else np.sqrt(2))
                    idx+=1
            vals,vecs=np.linalg.eigh(Z)
            factors=[[round(float(v)*scale) for v in (np.sqrt(t)*w/norms)]
                     for t,w in zip(vals,vecs.T) if t>0]
            block=dict(kind=kind,basis=basis,factors=factors)
            if isinstance(kind,tuple):
                block["kind"],block["axis"]=kind
            record["squares"].append(block)
        base.require(idx==len(z),"unread colored dual")
        return record
    if count_solver is not None:
        count_solver.append(solve_matrix)
    return solve_matrix(histogram)


def colored_floor(inst,mask,support,record,*,mean_cell=None,mixture_mask=None,histogram=None,plane_case=None,gram_cache=None,cell_box=None,marginal_terms=None,paired_rows=(),external_profile=None,zero_objective=False,axis_pair=False):
    """Evaluate a dual on the uniform Aut(G) orbit of each physical configuration.

    The pairwise distances need not be invariant. Products are formed before
    averaging, and the bounds used to normalize each distance are invariant.
    Center and harmonic matrices are Grams before averaging: for harmonic
    degree l the entry is a positive multiple of |v|^l |w|^l P_l(cos theta)
    by the spherical harmonic addition formula in three dimensions.
    """
    req=base.require
    fragment = inst.n==7
    req(set(record).isdisjoint(("force_projections","joint_force_errors","gamma_profile","force_covariance",
                                "stationary_extents")),"projected forces require a physical cell receipt")
    req((inst.d,inst.rho,inst.tau)==(D,RHO,TAU) and inst.n in (7,N)
        and inst.is_stationary is (not fragment) and record["mask"]==mask,
        "different colored moment premises")
    if marginal_terms is not None:
        req(not marginal_terms and mixture_mask is None and mean_cell is None
            and plane_case is None and "maximum_edge" not in record and "order_products" not in record,
            "moment profile needs an unconditional native dual")
    fixed=tuple(record.get("fixed_edges",()))
    req(not fixed or (not fragment and mixture_mask is not None and cell_box is not None and record["degree"]==6),
        "fixed moment labels require a sextic cell")
    geometry=moment_geometry(inst.n)
    edge_count=comb(inst.n,2)
    if fragment:
        # The heptamer subset lower bounds use the weaker threshold 2/5.
        # Each designated weak octamer edge satisfies V >= -3/10 >= -2/5.
        extra_keys=set(record.get("localizers",{}))
        req(record["virial"]==0 and not record.get("profiles")
            and not record.get("force") and not record.get("marginal_force")
            and extra_keys<=({"orbit_mean_lower","orbit_mean_upper","orbit_mean_window"} if mean_cell is not None else set())
            and "maximum_edge" not in record and "order_products" not in record
            and all(b["kind"] in {"scalar","center","tensor","harmonic4","direction","plane_tensor","area","volume","harmonic3"}|extra_keys for b in record["squares"]),
            "isolated equilibrium or octamer constraints in fragment certificate")
    box=MomentBox(colored_support(support))
    mixture=None
    if mixture_mask is None:
        req("physical_mask" not in record,"unexpected mixed orbit domain")
    else:
        req(not fragment and mean_cell is None and record.get("physical_mask")==mixture_mask and
            "inductive_subsets" in record and "subsets" in record and "order_products" not in record
            and "maximum_edge" not in record,"invalid mixed orbit proof")
        outer,mixture=mixed_orbit_domain(inst,mask,mixture_mask,cell_box,fixed=fixed)
        req(box==outer,"mixed orbit support differs")
    if histogram is None:
        req("long_pair_count" not in record,"unexpected long-pair count")
    else:
        req(not fragment and mask==0 and mean_cell is None and mixture_mask is None and
            record.get("long_pair_count")==histogram and "maximum_edge" not in record and "order_products" not in record,
            "unrelated histogram restriction")
        outer,mixture=diameter_histogram(inst,histogram)
        req(box==outer,"long-pair normalization differs")
    orbits=edge_orbits(mask,fixed) if fixed else geometry.edge_orbits(mask)
    req(all(len({box[e] for e in orbit})==1 for orbit in orbits) and all(a<b for a,b in box),
        "colored normalization does not commute with the graph group")
    scale=record["scale"]
    degree=record["degree"]
    req(type(scale) is int and scale>0 and degree in (4,6),"invalid colored moment scale")
    ids,reps=moment_orbits(mask,degree,fixed) if fixed else geometry.moment_orbits(mask,degree)
    denom=scale**2*inst.n**2*64*4096**6
    residual=[0]*len(reps)
    if plane_case is None:
        req("plane_case" not in record and "plane_weights" not in record,"unexpected signed-volume restriction")
    else:
        req(mixture_mask==131 and mask==triangle_plane_tag(plane_case) and record["plane_case"]==plane_case,
            "unrelated signed-volume restriction")
        for poly,w in zip(triangle_plane_rows(box,plane_case),record["plane_weights"],strict=True):
            req(type(w) is int and w>=0,"invalid plane multiplier")
            for mon,c in poly.items():
                residual[ids[mon]]+=w*c*(denom//scale)
    def valid_edges(edges,maximum):
        req(len(edges)<=maximum and all(type(i) is int and 0<=i<edge_count for i in edges),"invalid colored monomial")
    for pos,neg,weight in record["box"]:
        valid_edges([*pos,*neg],degree)
        req(type(weight) is int and weight>=0,"invalid colored box multiplier")
        for m,v in moment_box_product(pos,neg).items():
            residual[ids[m]]-=v*weight*(denom//scale)
    for rows,cols,x,weight in record["rank"]:
        req(all(len(a)==4 and tuple(sorted(set(a)))==tuple(a) and all(type(i) is int and 1<=i<inst.n for i in a)
                for a in (rows,cols)) and type(weight) is int,"invalid colored rank minor")
        valid_edges(x,degree-4)
        k=moment_code(x)
        for m,v in geometry.colored_minor(box,tuple(rows),tuple(cols)).items():
            residual[ids[m+k]]+=v*weight*(denom//(4096**4*scale))
    for anchor,rows,cols,x,weight in record.get("clique_rank",()):
        req(not fragment and mixture_mask is not None and degree==6 and type(anchor) is int and 0<=anchor<N
            and all(len(v)==4 and v==sorted(set(v)) and all(type(i) is int and 0<=i<N and i!=anchor for i in v)
                    for v in (list(rows),list(cols))) and type(weight) is int,"invalid labeled clique minor")
        valid_edges(x,degree-4)
        shift=moment_code(x)
        for m,c in colored_minor(box,tuple(rows),tuple(cols),anchor).items():
            residual[ids[m+shift]]+=c*weight*(denom//(4096**4*scale))
    profiles=[]
    for p in record.get("profiles",[]):
        req(len(p)==len(set(box)) and all(1<=len(cs)<=6 for cs in p),"invalid force profiles")
        profiles.append(dict(zip(sorted(set(box)),[tuple(map(F,cs)) for cs in p])))
    force_data={}
    orbit_virial=[len(orbit)*F(record["virial"],scale) for orbit in orbits]
    for t,i,k,sign,centered,weight in record.get("marginal_force",()):
        req(all(type(v) is int for v in (t,i,k,sign,weight)) and 0<=t<len(profiles) and
            0<=i<N and 0<=k<N and i!=k and sign in (-1,1) and type(centered) is bool and weight>=0,
            "invalid marginal force multiplier")
        poly,coeff=marginal_force_row(box,i,k,profiles[t],sign,centered)
        for m,v in poly.items():
            residual[ids[m]]+=weight*v*(denom//scale)
        for j,orbit in enumerate(orbits):
            orbit_virial[j]+=F(weight,scale)*sum(coeff[e] for e in orbit)
    for t,i,k,sign,e,negative,weight in record.get("force",[]):
        req(all(type(v) is int for v in (t,i,k,sign,e,negative,weight)) and 0<=t<len(profiles)
            and 0<=i<N and 0<=k<N and i!=k and sign in (-1,1) and -1<=e<EDGE_COUNT and
            negative in (0,1) and weight>=0,"invalid colored force row")
        if (t,i,k) not in force_data:
            force_data[t,i,k]=approximate_force(box,i,k,profiles[t])
        poly,error=force_data[t,i,k]
        for m,v in force_product_row(poly,error,sign,e,negative).items():
            residual[ids[m]]+=v*weight*(denom//scale)
    if "order_products" in record:
        req(mask==1 and record.get("maximum_edge") is True,"unjustified maximum-edge inequality")
        for e,pos,neg,w in record["order_products"]:
            req(type(w) is int and w>=0,"invalid maximum-edge multiplier")
            for m,c in maximum_edge_row(box,e,pos,neg).items():
                residual[ids[m]]+=c*w*(denom//scale)
    monomials={moment_code(a) for k in range(1+degree//2)
               for a in combinations_with_replacement(range(edge_count),k)}
    # Keep fractional row contributions separate from the integer Gram
    # sums. Most source polynomial products have the same orbit moment.
    rational_residual = residual
    residual = [0]*len(reps)
    extra = {}
    for family,coeffs in record.get("localizers",{}).items():
        if family.startswith(CELL_LOCALIZERS):
            req(not fragment and degree==6 and mixture_mask is not None and cell_box is not None
                and marginal_terms is None and inst.is_stationary,"unattached sparse cell localizer")
            extra[family]=cell_localizer_polynomial(inst,box,family,coeffs)
            continue
        if family.startswith("sublevel_energy_"):
            req(inst.n==N and degree==6 and mixture_mask is not None and cell_box is not None
                and len(coeffs)==1 and family==f"sublevel_energy_{coeffs[0]}","unattached energy localizer")
            extra[family]=sublevel_energy_polynomial(inst,box,coeffs[0])
            continue
        if family.startswith("closest_axis_"):
            req(axis_pair is True and not fragment and mask==1 and mixture_mask in (0,1)
                and tuple(fixed)==(census.edges(N).index((2,3)),) and degree==6 and
                len(coeffs)==1 and type(coeffs[0]) is int and coeffs[0] in (0,1)
                and family==f"closest_axis_{coeffs[0]}","unattached axial packing localizer")
            extra[family]=closest_axis_polynomials(box)[coeffs[0]]
            continue
        if family.startswith("fragment_complement_"):
            req(not fragment and degree==6 and mixture_mask is not None and cell_box is not None
                and len(coeffs)==1 and type(coeffs[0]) is int and 0<=coeffs[0]<len(paired_rows)
                and family==f"fragment_complement_{coeffs[0]}","unattached fragment complement")
            extra[family],_=fragment_complement_polynomial(inst,box,orbits,paired_rows[coeffs[0]])
            continue
        if family.startswith("clique_rank_distance_"):
            req(not fragment and mixture_mask is not None,"unexpected clique rank localizer")
            extra[family]=colored_rank_polynomial(box,coeffs)
            continue
        if family.startswith("orbit_mean_"):
            req(mean_cell is not None and coeffs==[],"missing external orbit mean premise")
            extra[family]=orbit_mean_polynomial(box,mean_cell,family)
            continue
        req(mask == 0 and degree == 6,"unsupported physical localizer")
        base_family=family
        if family.startswith("edge_pair_"):
            base_family,suffix=family.rsplit("_",1)
            req(suffix==''.join(map(str,coeffs)),"edge product label differs")
        extra[family] = support_polynomial(box,(base_family,tuple(coeffs)))
    for block in record["squares"]:
        kind=block["kind"]
        basis,factors=block["basis"],block["factors"]
        if kind.startswith(CELL_LOCALIZERS):
            req(kind in extra and any(basis==[[[0,1]],[[moment_code((o[0],)),1]]] for o in orbits),
                "unexpected two-element localizing basis")
        plane = kind in ("plane_tensor","plane_harmonic3")
        axis = block.get("axis")
        if plane:
            req(type(axis) is int and 0<=axis<edge_count and exterior_degree(kind)<=degree,"invalid plane axis/degree")
        physical_kernel = plane or kind in (*EXTERIOR_KINDS,"direction")
        req(set(block)=={"kind","basis","factors"}|({"axis"} if plane else set()) and (kind in ("scalar","tensor","center","harmonic4","edge_x","edge_one_minus_x","edge_x_one_minus_x") or kind in extra or physical_kernel) and
            all(len(f)==len(basis) and all(type(v) is int for v in f) for f in factors),
            "invalid colored square factors")
        localizers = {"edge_x":((1,1),), "edge_one_minus_x":((0,1),(1,-1)),
                      "edge_x_one_minus_x":((1,1),(2,-1))}
        scalar = kind == "scalar" or kind in localizers or kind in extra
        if kind in localizers:
            req(mask == 0 and degree == 6, "invalid edge-localizing geometry")
        for polynomial in basis:
            for label,v in polynomial:
                req(type(v) is int,"invalid square coefficient")
                if scalar:
                    req(type(label) is int and label in monomials,"invalid colored scalar basis")
                    if kind in extra:
                        limit=2 if kind=="triangle_area" or kind.startswith(("edge_pair_","sublevel_energy_")) else 1
                        req(sum((label>>(3*e)) & 7 for e in range(EDGE_COUNT)) <= limit,"invalid localizing square")
                    if kind in localizers:
                        req(sum((label>>(3*e)) & 7 for e in range(EDGE_COUNT)) <= 2,
                            "invalid localizing degree")
                elif plane or kind=="direction":
                    req(len(label)==2 and all(type(x) is int for x in label),"invalid angular basis")
                    slot,shift=label
                    if plane:
                        req(0<=slot<inst.n and slot not in census.edges(inst.n)[axis] and
                            (shift==-1 or kind=="plane_tensor" and degree==6 and 0<=shift<edge_count),"invalid plane vertex")
                    else:
                        req(0<=slot<edge_count and shift in (-1,slot),"invalid directed edge multiplier")
                elif kind in EXTERIOR_KINDS:
                    slots = comb(inst.n-1,2) if kind=="area" else comb(inst.n-1,3) if kind=="volume" else edge_count
                    req(len(label)==2 and all(type(i) is int for i in label) and
                        0<=label[0]<slots and exterior_degree(kind)<=degree and
                        (label[1]==-1 or (exterior_degree(kind)<=min(3,degree-2) and label[1]==0)), "invalid exterior Gram basis")
                else:
                    req(len(label)==2 and all(type(i) is int for i in label) and
                        0<=label[0]<(inst.n if kind=="center" else edge_count) and -1<=label[1]<((2*edge_count) if degree==6 else edge_count) and
                        (kind!="harmonic4" or label[1]==-1),"invalid physical Gram basis")
        divisor=1 if scalar else (2*4096)**exterior_degree(kind) if physical_kernel else geometry.harmonic_scaling(kind)
        factor=denom//(scale**2*divisor)
        cached=None
        if gram_cache is not None:
            normalized_basis=tuple(tuple((tuple(k) if isinstance(k,(tuple,list)) else k,v) for k,v in row)
                                   for row in basis)
            key=(inst.n,mask,degree,box,kind,axis,tuple(sorted(extra.get(kind,{}).items())),normalized_basis)
            cached=gram_cache.setdefault(key,{})
        def gram_coefficients(first,second):
            coefficients = defaultdict(int)
            for label,v in first:
                for other,w in second:
                    vw = v*w
                    if kind == "scalar":
                        coefficients[ids[label+other]] += vw
                    elif kind in extra:
                        for shift,local_weight in extra[kind].items():
                            coefficients[ids[label+other+shift]] += local_weight*vw
                    elif kind in localizers:
                        for shift,sign in localizers[kind]:
                            coefficients[ids[label+other+shift]] += sign*vw
                    else:
                        offset = geometry.harmonic_offset(label[1])+geometry.harmonic_offset(other[1])
                        kernel = (exterior_kernel(box,kind,label[0],other[0],axis) if physical_kernel else
                                  geometry.harmonic_kernel(box,kind,label[0],other[0]))
                        for k,t in kernel.items():
                            coefficients[ids[k+offset]] += vw*t
            return tuple((m,v) for m,v in coefficients.items() if v)
        for i,first in enumerate(basis):
            for j,second in enumerate(basis[:i+1]):
                weight=sum(f[i]*f[j] for f in factors)*(1+(i!=j))*factor
                if not weight:
                    continue
                if cached is None:
                    coefficients=gram_coefficients(first,second)
                else:
                    if (i,j) not in cached:
                        cached[i,j]=gram_coefficients(first,second)
                    coefficients=cached[i,j]
                target = rational_residual if kind in extra else residual
                for moment,coefficient in coefficients:
                    target[moment] -= coefficient*weight
    residual = [int_part + frac_part for int_part, frac_part in zip(residual,rational_residual,strict=True)]
    req(len(record["marginals"])==len(orbits) and type(record["virial"]) is int,"invalid colored marginals")
    req(not zero_objective or (not fragment and cell_box is not None and mixture_mask is not None and marginal_terms is None),
        "zero-objective ray outside a labeled physical cell")
    cap_weight=record.get("energy_cap_weight",0)
    req(type(cap_weight) is int and cap_weight>=0 and (not cap_weight or
        (degree==6 and not fragment and mixture_mask is not None and cell_box is not None and marginal_terms is None)),
        "energy ceiling multiplier outside its physical sublevel")
    multiplier=F(cap_weight,scale)
    lower=-multiplier*inst.U
    energy_weights=[(int(not zero_objective)+multiplier)*len(o) for o in orbits]
    if "subsets" in record:
        physical_mask=0 if record.get("maximum_edge") is True else mask
        if mixture_mask is not None:
            cell_costs=record.get("cell_fragment_costs",False)
            req(type(cell_costs) is bool and (not cell_costs or cell_box is not None),"missing colored cell for fragment costs")
            subs=mixed_orbit_subsets(mask,mixture_mask,record["inductive_subsets"],cell_box if cell_costs else None,fixed=fixed)
        elif "inductive_subsets" in record:
            req(not fragment or record["inductive_subsets"]=={},"recursive seven-vertex moment premise")
            subs=inductive_moment_subsets(inst.n,mask,physical_mask,record["inductive_subsets"])
        else:
            subs=geometry.colored_subsets(mask) if fragment else colored_subsets(mask,physical_mask)
        req(len(record["subsets"])==len(subs),"incomplete colored subset dual")
        for weight,(counts,floor) in zip(record["subsets"],subs):
            req(type(weight) is int and weight>=0,"invalid subset multiplier")
            lower+=F(weight,scale)*floor
            for j,count in enumerate(counts):
                energy_weights[j]-=F(weight,scale)*count
    weights=record.get("paired_weights",[])
    req(len(paired_rows)==len(weights) and (not weights or mixture_mask is not None),
        "paired weights lack their embedded fragment cover")
    for w,(counts,floor) in zip(weights,paired_rows,strict=True):
        req(type(w) is int and w>=0,"negative paired fragment multiplier")
        lower+=F(w,scale)*floor
        for j,count in enumerate(counts):
            energy_weights[j]-=F(w,scale)*count
    profile_parts=None
    budgets=record.get("native_budgets",[])
    if "native_budgets" in record:
        req(isinstance(budgets,list) and len(budgets)==2 and "native_budget" not in record and degree==6,
            "invalid joint marginal receipt")
    elif "native_budget" in record:
        budgets=[record["native_budget"]]
    if budgets:
        req(mixture_mask is not None and cell_box is not None and marginal_terms is None,"unrelated inherited budget")
        req(all(isinstance(name,str) and type(raw) is int and raw>=0 for name,raw in budgets),
            "invalid inherited multiplier")
        multipliers=[F(raw,scale) for _,raw in budgets]
        floors,profile_parts=joint_profile_parts(inst,mixture_mask,orbits,cell_box,[name for name,_ in budgets],external_profile)
        lower+=sum(w*f for w,f in zip(multipliers,floors,strict=True))
    for index,(orbit,values,energy_weight,virial_weight) in enumerate(zip(orbits,record["marginals"],energy_weights,orbit_virial,strict=True)):
        req(len(values)==degree+1 and all(type(v) is int for v in values),"invalid colored scalar polynomial")
        e=orbit[0]
        for k,v in enumerate(values):
            residual[ids[k*moment_code((e,))]]+=v*(denom//scale)
        lo,hi=box[e]
        coefficients=[F(v,scale) for v in values]
        if profile_parts is not None:
            n=len(orbit)
            for mass,a,b,profiles_at_edge in profile_parts[index]:
                polynomial=[v/n for v in subinterval_polynomial(coefficients,(lo,hi),(a,b))]
                energy,virial,offset=F(energy_weight,n),F(virial_weight,n),F(0)
                for multiplier,(domain,p,w,t,minimum) in zip(multipliers,profiles_at_edge,strict=True):
                    parent=subinterval_polynomial(p,domain,(a,b))
                    if len(parent)>len(polynomial):
                        polynomial.extend([F(0)]*(len(parent)-len(polynomial)))
                    for k,v in enumerate(parent):
                        polynomial[k]+=multiplier*v
                    energy+=multiplier*(w-1)
                    virial+=multiplier*t
                    offset+=multiplier*minimum
                lower+=mass*(marginal_floor(a,b,polynomial,energy,virial)-offset)
            continue
        for mass,a,b in (mixture[index] if mixture else [(len(orbit),lo,hi)]):
            polynomial=subinterval_polynomial(coefficients,(lo,hi),(a,b))
            minimum=marginal_floor(a,b,polynomial,energy_weight,virial_weight)
            lower+=F(mass,len(orbit))*minimum
            if marginal_terms is not None:
                marginal_terms.append((orbit,(a,b),polynomial,energy_weight,virial_weight,minimum))
    return lower+F(residual[0]+sum(min(0,c) for c in residual[1:]),denom)



@lru_cache(maxsize=4)
def area_cone(wcols):
    # Binet-Cauchy: these are Gram entries of (2 v_i x v_j) with
    # v_i = x_i - x_0. Products of two squared distances are W columns.
    pairs = census.edges(N)
    lookup = sdp._lift_indices(len(pairs))
    def gram(i,j):
        terms = defaultdict(int)
        for a,b,sign in ((0,i,1),(0,j,1),(i,j,-1)):
            if a!=b:
                terms[pairs.index(tuple(sorted((a,b))))] += sign
        return terms
    wedges = tuple(combinations(range(1,N),2))
    entries = []
    for (i,j),(k,l) in combinations_with_replacement(wedges,2):
        terms = defaultdict(int)
        for a,b,sign in ((k,l,1),(l,k,-1)):
            for e,c in gram(i,a).items():
                for f,d in gram(j,b).items():
                    terms[wcols[lookup[min(e,f),max(e,f)]]] += sign*c*d
        entries.append(base.ExactRow(terms,0,"area_gram"))
    return sdp.PSDConeSpec("area_gram",len(wedges),tuple(entries))


def force_square_upper(lo):
    # gamma(q)^2 = u(q)^2*(V(q)+1)/q. u decreases, and V+1 >= 0.
    return POTENTIAL.u_interval(Interval.rational(lo)).square().bounds()[1] / lo


@lru_cache(maxsize=1024)
def gamma_square_grid(lo,hi):
    values,curvatures,error = base.morse_lift_grid(POTENTIAL,lo,hi)
    step=(hi-lo)/len(curvatures)
    intervals=[]
    for j,row in enumerate(curvatures):
        q=Interval.rational(lo+j*step,lo+(j+1)*step)
        u=POTENTIAL.u_interval(q)
        gamma=POTENTIAL.gamma_interval(q)
        derivative=(RHO*(u-2*u.square())/q-(u.square()-u)*q.sqrt().inverse_power(3))/2
        second=2*(derivative.square()+gamma*Interval.rational(*row[4]))
        intervals.append(second.bounds())
    return values,curvatures,intervals,error


def gamma_square_ceiling(lo,hi,params):
    values,curvatures,seconds,error = gamma_square_grid(lo,hi)
    heights=[]
    for fields in values:
        g=Interval.rational(*fields[4]).square().bounds()[1]
        heights.append(g-sum(d*value[d<0] for d,value in zip(params,fields,strict=True)))
    # Upper chord error is controlled by the lower bound on the second derivative.
    return max(max(a,b)-error*min(F(0),g[0]-sum(d*v[d>0] for d,v in zip(params,row,strict=True)))
               for a,b,g,row in zip(heights,heights[1:],seconds,curvatures))


def fitted_gamma_square(model,e,primal):
    import numpy as np
    from scipy.optimize import linprog,OptimizeWarning
    from warnings import catch_warnings,filterwarnings
    lo,hi=model.box[e]
    grid=np.linspace(float(lo),float(hi),81)
    u=np.exp(float(RHO)*(1-np.sqrt(grid)))
    g=(u*u-u)/np.sqrt(grid)
    samples=np.column_stack((np.ones(len(grid)),grid,grid*grid,u,u*u,g,grid*g))
    observed=[1,*[primal[i] for i in base.morse_lift_columns(model,e)]]
    with catch_warnings():
        filterwarnings("ignore",message="Unrecognized options detected",category=OptimizeWarning)
        fit=linprog(observed,A_ub=-samples,b_ub=-(g*g),
                    bounds=[(-32,32)]*len(observed),options={"threads":1})
    if not fit.success:
        return None
    params=tuple(F(round(float(d)*2**18),2**18) for d in fit.x[1:])
    upper=gamma_square_ceiling(lo,hi,params)
    c=F((upper*2**32).__ceil__(),2**32)
    return [list(map(str,params)),str(c),str(lo),str(hi)]


def force_square_row(model,edge,vector,envelope=None):
    # 2 gamma (a+bq) - (a+bq)^2 <= gamma^2 <= K (V+1).
    require(type(edge) is int and 0 <= edge < EDGE_COUNT and len(vector)==EDGE_COUNT+1,
            "invalid force square")
    a,*b = map(F,vector)
    K = force_square_upper(model.box[edge][0])
    cols = model.variables
    terms = [(cols["gamma"][edge],2*a)]
    for i,bi in enumerate(b):
        if not bi:
            continue
        z = cols["tau"][edge] if i==edge else cols["force_product"][edge*(EDGE_COUNT-1)+i-(i>edge)]
        terms.extend(((z,2*bi),(cols["s"][i],-2*a*bi)))
    for (i,j),k in sdp._lift_indices(EDGE_COUNT).items():
        if b[i] and b[j]:
            terms.append((cols["W"][k],-(1+(i!=j))*b[i]*b[j]))
    if envelope is None:
        terms.extend((i,-K*c) for i,c in sdp._energy_terms(cols,edge))
        ceiling = K
    else:
        raw,upper,low,high = envelope
        params = tuple(map(F,raw))
        lo,hi = F(low),F(high)
        ceiling = F(upper)
        require(len(params)==6 and 0<lo<=model.box[edge][0]<=model.box[edge][1]<=hi
                and ceiling>=gamma_square_ceiling(lo,hi,params),"invalid squared-force support")
        terms.extend((j,-d) for j,d in zip(base.morse_lift_columns(model,edge),params,strict=True))
    return sdp._row(terms,a*a+ceiling,"force_square")


def propose_force_squares(model,primal):
    import numpy as np
    if primal is None:
        return []
    cols = model.variables
    M = np.empty((EDGE_COUNT+1,EDGE_COUNT+1))
    M[0,0]=1
    M[0,1:]=M[1:,0]=[primal[i] for i in cols["s"]]
    for (i,j),k in sdp._lift_indices(EDGE_COUNT).items():
        M[i+1,j+1]=M[j+1,i+1]=primal[cols["W"][k]]
    eigen,U = np.linalg.eigh(M)
    inverse = (U / np.maximum(eigen,0.0001)) @ U.T
    proposed = []
    for e in range(EDGE_COUNT):
        t = np.array([primal[cols["gamma"][e]],*[primal[cols["tau"][e] if f==e else
                       cols["force_product"][e*(EDGE_COUNT-1)+f-(f>e)]] for f in range(EDGE_COUNT)]])
        b = inverse@t
        norm = max(1.,np.max(abs(b))/16.)
        vector=[str(F(round(float(x/norm)*4096),4096)) for x in b]
        for envelope in (None,fitted_gamma_square(model,e,primal)):
            row=force_square_row(model,e,vector,envelope)
            if sum(float(c)*primal[i] for i,c in row.terms.items()) > float(row.rhs)+1.e-5:
                proposed.append([e,vector,envelope] if envelope is not None else [e,vector])
    return proposed


def edge_localizers(model, edge):
    """Affine nonnegative multipliers in (1, q_edge, gamma_edge)."""
    from run_morse7_rho3 import gamma_residual
    lo, hi = model.box[edge]
    slope, low, high = gamma_residual(lo, hi)
    return ((-lo, 1, 0), (hi, -1, 0), (-low, -slope, 1), (high, slope, -1))


def gamma_product_column(model, edge, other):
    if edge == other:
        return model.variables["tau"][edge]
    return model.variables["force_product"][edge*(EDGE_COUNT-1)+other-(other>edge)]


@lru_cache(maxsize=8192)
def gamma_support_line(a,b,slope,sign):
    coeff=(-sign*slope,0,0,0,sign,0)
    upper=base.morse_lift_upper(POTENTIAL,a,b,coeff)
    return F((upper*2**32).__ceil__(),2**32)


def conditional_gamma_row(model,e,f,raw,sign,side):
    require(type(e) is int and type(f) is int and 0<=e<EDGE_COUNT and 0<=f<EDGE_COUNT
            and type(raw) is int and sign in (-1,1) and side in (0,1),"invalid conditional force line")
    k=F(raw,4096)
    b=gamma_support_line(*model.box[e],k,sign)
    q=model.box[f][side]
    t=1-2*side
    v=model.variables
    # sign*(gamma_e-k*q_e) <= b, multiplied by t*(q_f-q) >= 0.
    return sdp._row([(gamma_product_column(model,e,f),t*sign),
                     (v["W"][sdp._lift_indices(EDGE_COUNT)[min(e,f),max(e,f)]],-t*sign*k),
                     (v["gamma"][e],-t*sign*q),(v["s"][e],t*sign*k*q),(v["s"][f],-t*b)],
                    -t*b*q,"conditional_force_curve")


def propose_conditional_gamma(model,primal):
    import numpy as np
    m=EDGE_COUNT
    v=model.variables
    means=np.array([primal[j] for j in v["s"]])
    W=sdp._lift_indices(m)
    candidates=[]
    for e,(a,b) in enumerate(model.box):
        if a==b:
            continue
        q=np.linspace(float(a),float(b),49)
        u=np.exp(3*(1-np.sqrt(q)))
        fun=u*(u-1)/np.sqrt(q)
        slopes=np.unique(np.rint(4096*np.diff(fun)/np.diff(q)).astype(int))
        qq=np.asarray([primal[v["W"][W[min(e,f),max(e,f)]]] for f in range(m)])
        gq=np.asarray([primal[gamma_product_column(model,e,f)] for f in range(m)])
        for sign in (1,-1):
            heights=(sign*(fun[None,:]-slopes[:,None]/4096*q)).max(axis=1)
            d=(sign*(primal[v["gamma"][e]]-slopes/4096*means[e])-heights)
            mixed=sign*(gq-slopes[:,None]/4096*qq)-heights[:,None]*means
            for side in (0,1):
                ends=np.array([float(interval[side]) for interval in model.box])
                violations=(1-2*side)*(mixed-d[:,None]*ends)
                for f,k in enumerate(violations.argmax(axis=0)):
                    if violations[k,f]>1.e-5:
                        candidates.append((violations[k,f],[e,f,int(slopes[k]),sign,side]))
    kept=[]
    for _,params in sorted(candidates,reverse=True)[:160]:
        row=conditional_gamma_row(model,*params)
        if sum(float(c)*primal[j] for j,c in row.terms.items())>float(row.rhs)+1.e-6:
            kept.append(params)
    return kept


def local_gram_row(model, edge, selector, weights):
    # For zero-sum weights, sum_(i<j) w_i*w_j*q_ij = -|sum_i w_i*x_i|^2.
    require(type(edge) is int and 0 <= edge < EDGE_COUNT and type(selector) is int
            and 0 <= selector < 4 and len(weights) == N and all(type(w) is int for w in weights)
            and sum(weights) == 0, "invalid localized Gram direction")
    a,b,c = edge_localizers(model,edge)[selector]
    lookup = sdp._lift_indices(EDGE_COUNT)
    cols = model.variables
    terms = []
    for f,(i,j) in enumerate(census.edges(N)):
        factor = F(weights[i]*weights[j], 1 << 24)
        if factor:
            terms.extend(((cols["s"][f], a*factor),
                          (cols["W"][lookup[min(edge,f),max(edge,f)]], b*factor),
                          (gamma_product_column(model,edge,f), c*factor)))
    return sdp._row(terms,0,"localized_distance_gram")


def propose_local_gram(model, primal):
    import numpy as np
    if primal is None:
        return []
    cols = model.variables
    pairs = census.edges(N)
    lookup = sdp._lift_indices(EDGE_COUNT)
    gram = np.asarray(sdp._gram_map(N), dtype=float)
    q = np.asarray([primal[k] for k in cols["s"]])
    cuts = []
    for e in range(EDGE_COUNT):
        qq = np.asarray([primal[cols["W"][lookup[min(e,f),max(e,f)]]] for f in range(EDGE_COUNT)])
        gq = np.asarray([primal[gamma_product_column(model,e,f)] for f in range(EDGE_COUNT)])
        for selector, (a,b,c) in enumerate(edge_localizers(model,e)):
            matrix = gram @ (float(a)*q + float(b)*qq + float(c)*gq)
            values, vectors = np.linalg.eigh(matrix)
            for idx in np.flatnonzero(values < -1e-6):
                w = np.rint(4096*vectors[:,idx]).astype(int).tolist()
                w[-1] = -sum(w[:-1])
                cuts.append((values[idx], e, selector, w))
    return [[e,k,w] for _,e,k,w in sorted(cuts)[:80]]


@lru_cache(maxsize=2)
def seven_snapshot(path,version):
    return {int(k):F(v["floor"]) for k,v in read_json(path)["fragments"].items()}


def available_seven_floors():
    path=ARCHIVES/"seven_moment_fragments.json.gz"
    floors=dict(seven_snapshot(path,path.stat().st_mtime_ns)) if path.is_file() else {}
    for p in (ARCHIVES/"angular_fragments").glob("*.json.gz"):
        code=int(p.name.split(".")[0])
        value=angular_fragment_floor(p,p.stat().st_mtime_ns)
        floors[code]=max(value,floors.get(code,value))
    return floors


@lru_cache(maxsize=64)
def angular_fragment_floor(path,version):
    return F(read_json(path)["floor"])


def selected_seven_floors(mask):
    floors=available_seven_floors()
    return {str(code):str(floors[code]) for _,code,_ in induced(N,mask,(7,)) if code in floors}


@lru_cache(maxsize=1)
def seven_exclusions(path,version):
    return {int(k) for k,row in read_json(path)["weights"].items() if F(row["floor"])>UPPER}


def with_seven_floors(bounds,floors):
    if floors:
        recorded=available_seven_floors()
        bounds=dict(bounds)
        for code,value in floors.items():
            key=int(code)
            bound=F(value)
            require(str(key)==code and key in recorded and bounds[7,key]<=bound<=recorded[key],
                    "missing stronger seven-vertex energy bound")
            bounds[7,key]=bound
    return bounds


@lru_cache(maxsize=2)
def native_moment_support(instance, mask, parent_json):
    parent = json.loads(parent_json)
    require(parent.get("extrema_rounds", 0) == 0 and "maximum_edge" not in parent
            and "order_products" not in parent, "native contraction requires an unconditional root moment")
    root = sdp.initial_box(instance, mask)
    lower = colored_floor(instance, mask, root, parent)
    require(lower == F(parent["floor"]), "native contraction parent bound differs")
    return slack_support(instance, mask, root, parent, lower)


def force_root_model(instance,mask,bounds,cuts,with_residuals,box=None):
    from run_morse7_rho3 import with_force_residuals
    bounds=with_seven_floors(bounds,cuts.get("seven_floors"))
    order = sdp.order_chain(N,mask)
    root = sdp.initial_box(instance,mask) if box is None else box
    if "moment_support" in cuts:
        tightened = native_moment_support(instance, mask, json.dumps(cuts["moment_support"], sort_keys=True))
        require(tightened is not None, "inconclusive native moment support")
        root = tuple((max(a, c), min(b, d)) for (a, b), (c, d) in zip(root, tightened, strict=True))
        if any(a > b for a, b in root):
            return None
    support = fragment_exclusion_support(instance,mask,root,order,rank=True,prior=LOWER,
                                         short_cut=instance.r_min,radon=True,fragment_bounds=bounds)
    if support is None:
        return None
    model = curved_exclusion_model(instance,mask,support,order,cuts["rank"],LOWER,
                                   integrated_pairs=True,fragment_bounds=bounds)
    model = base.with_pair_moment_rows(model,cuts["pair"])
    model = base.with_morse_lift_rows(model,cuts["lift"])
    if cuts.get("force_squares"):
        rows = tuple(force_square_row(model,*entry) for entry in cuts["force_squares"])
        model = replace(model,inequalities=(*model.inequalities,*rows))
    if cuts.get("area") is True:
        model = replace(model,psd_cones=(*model.psd_cones,area_cone(model.variables["W"])))
    if with_residuals:
        model = with_force_residuals(model)
    if cuts.get("local_gram"):
        model = replace(model, inequalities=(*model.inequalities,
                        *(local_gram_row(model,*r) for r in cuts["local_gram"])))
    return model


def force_root_task(instance,seconds,mask,*,area=False,local_gram=False,seven=False,moment_support=False):
    path = ARCHIVES / "root_bounds" / f"{mask}.json.gz"
    best = read_json(path) if path.is_file() else None
    if best is not None and (not area or best["floor"] is None or F(best["floor"])>UPPER):
        return mask,best["floor"]
    bounds = table_bounds()
    cuts = dict(best["cuts"]) if best is not None else {"rank":[], "pair":[], "lift":[]}
    if moment_support:
        source = ARCHIVES / f"{mask}.moment_floor.json.gz"
        if not source.exists():
            return mask, "missing parent"
        parent = read_json(source)
        if parent.get("extrema_rounds", 0):
            return mask, "parent already uses extremal contraction"
        tightened = native_moment_support(instance, mask, json.dumps(parent, sort_keys=True))
        if tightened is None or tightened == sdp.initial_box(instance, mask):
            return mask, "uncontracted support"
        cuts["moment_support"] = parent
    if area:
        cuts["area"] = True
    if seven:
        cuts["seven_floors"]=selected_seven_floors(mask)
    for attempt in range(4 if area else 2):
        residuals = bool(attempt) or area
        model = force_root_model(instance,mask,bounds,cuts,residuals)
        if model is None:
            best = {"cuts":cuts,"residuals":residuals,"proof":None,"floor":None}
            break
        result = sdp.solve(model, seconds=seconds)
        proof = result.certificate
        if proof is not None:
            floor = None if proof["farkas"] else base.round_down(result.lower)
            curve = {}
            if moment_support and floor is not None:
                alternate, coefficients = curve_dual(model, proof)
                if base.round_down(alternate) > floor:
                    floor = base.round_down(alternate)
                    curve["curve_coefficients"] = coefficients
            if best is None or floor is None or floor > F(best["floor"]):
                best = {"cuts":cuts,"residuals":residuals,"proof":proof,
                        "floor":None if floor is None else str(floor), **curve}
            if floor is None or floor > UPPER:
                break
        if result.primal is not None and (attempt == 0 or area):
            if local_gram:
                cuts={**cuts,"local_gram":[*cuts.get("local_gram",[]),*propose_local_gram(model,result.primal)]}
            if area:
                cuts={**cuts,"force_squares":[*cuts.get("force_squares",[]),*propose_force_squares(model,result.primal)]}
            cuts = {**cuts,"rank":[*cuts["rank"],*sdp.spectral_cuts(model,result.primal,limit=3)],
                    "pair":[*cuts["pair"],*base.propose_pair_moment_rows(model,result.primal)],
                    "lift":[*cuts["lift"],*base.propose_morse_lift_rows(model,result.primal)]}
    if best is not None:
        write_json(path,best)
        return mask,best["floor"]
    return mask,"unknown"


@lru_cache(maxsize=8192)
def curve_piece_floor(lo,hi,coeff):
    return -base.morse_lift_upper(POTENTIAL,lo,hi,tuple(-w for w in coeff))


def coupled_curve_weights(model,proof,columns):
    owner={col:e for e,group in enumerate(columns) for col in group}
    selected=[]
    for i,w in proof["linear"]:
        terms=model.inequalities[i].terms
        if not terms or len({owner.get(j,-1) for j in terms})!=1 or next(iter(terms)) not in owner:
            selected.append([i,w])
    return selected


def curve_dual(model,proof,coefficients=None,*,replay=False):
    """Move the separable part of a box dual back onto each exact Morse curve."""
    require(not proof["farkas"] and not model.orbits,"curve decomposition requires an unreduced energy dual")
    columns=[base.morse_lift_columns(model,e) for e in range(EDGE_COUNT)]
    reduced=dict(proof,linear=coupled_curve_weights(model,proof,columns))
    shifted=sdp.energy_objective(model)
    if coefficients is None:
        owner={j for group in columns for j in group}
        # This merely proposes a decomposition. Any rational coefficients
        # are sound since replay checks the modified objective explicitly.
        proposed=defaultdict(F,shifted)
        for key,rows in (("linear",model.inequalities),("equality",model.equalities)):
            for i,w in reduced[key]:
                for j,a in rows[i].terms.items():
                    if j in owner:
                        proposed[j]+=F(w,sdp.UNIT)*a
        for row in sdp.exact_psd_rows(model,reduced["factors"]):
            for j,a in row.terms.items():
                if j in owner:
                    proposed[j]+=a
        coefficients=[[str(F(round(proposed[j]*(1<<36)),1<<36)) for j in group] for group in columns]
    require(len(coefficients)==EDGE_COUNT,"incomplete scalar decomposition")
    add=F(0)
    for (lo,hi),group,raw in zip(model.box,columns,coefficients,strict=True):
        c=tuple(map(F,raw))
        for j,w in zip(group,c,strict=True):
            shifted[j]=shifted.get(j,0)-w
        cuts=[lo+(hi-lo)*k/4 for k in range(5)]
        bound=min(curve_piece_floor(a,b,c) for a,b in zip(cuts,cuts[1:]))
        if replay:
            points=base.morse_lift_grid(POTENTIAL,lo,hi)[0]
            for fields in (points[0],points[len(points)//2],points[-1]):
                require(bound<=sum(w*v[w>0] for w,v in zip(c,fields,strict=True)),
                        "scalar decomposition exceeds a physical energy-curve sample")
        add+=bound
    checker=sdp.replay_certificate if replay else sdp.certificate_bound
    return checker(model,reduced,objective=shifted)+add,coefficients


def curve_root(instance,mask):
    path=ARCHIVES/"root_bounds"/f"{mask}.json.gz"
    row=read_json(path)
    if row["floor"] is None or F(row["floor"])>UPPER:
        return
    model=force_root_model(instance,mask,table_bounds(),row["cuts"],row["residuals"])
    value,coefficients=curve_dual(model,row["proof"])
    floor=base.round_down(value)
    print(f"graph={mask} scalar curve floor={float(floor):.10f} previous={float(F(row['floor'])):.10f}",flush=True)
    if floor>F(row["floor"]):
        row.update(curve_coefficients=coefficients,floor=str(floor))
        write_json(path,row)


def curve_support(model, proof, coefficients, *, replay=False, slack_rows=None):
    """Use the unused scalar dual slack to bound each ordered physical edge."""
    lower, coefficients = curve_dual(model, proof, coefficients, replay=replay)
    return curve_support_from_bound(model,lower,coefficients,replay=replay,slack_rows=slack_rows)


def curve_support_from_bound(model,lower,coefficients,*,replay=False,slack_rows=None,gap_hint=None):
    require(lower <= UPPER, "curve support already excludes the sublevel")
    best_gap=None
    tightened = []
    minima = []
    for (lo, hi), raw in zip(model.box, coefficients, strict=True):
        c = tuple(map(F, raw))
        cuts = [lo + (hi-lo)*i/4 for i in range(5)]
        if not replay:
            cells=curve_cost_cells(lo,hi,c)
        else:
            cells = []
            for a, b in zip(cuts, cuts[1:]):
                values, curvatures, error = base.morse_lift_grid(POTENTIAL, a, b)
                endpoints = [sum(w*v[w < 0] for w,v in zip(c, row, strict=True)) for row in values]
                for i, hessian in enumerate(curvatures):
                    upper = sum(w*v[w > 0] for w,v in zip(c, hessian, strict=True))
                    small = min(endpoints[i], endpoints[i+1]) - error*max(0, upper)
                    step = (b-a)/len(curvatures)
                    if i in (0,len(curvatures)//2,len(curvatures)-1):
                        q = Interval.rational(a+(i+F(1,2))*step)
                        u = POTENTIAL.u_interval(q)
                        gamma = (u.square()-u)/q.sqrt()
                        fields = (q,q.square(),u,u.square(),gamma,q*gamma)
                        at_midpoint = sum(w*f for w,f in zip(c,fields,strict=True))
                        require(small<=at_midpoint.bounds()[1], "scalar subcell exceeds physical midpoint")
                    cells.append((a+i*step, a+(i+1)*step, small))
        minimum = min(small for _,_,small in cells)
        minima.append(minimum)
        if replay:
            require(minimum == min(-base.morse_lift_upper(POTENTIAL,a,b,tuple(-w for w in c))
                                   for a,b in zip(cuts,cuts[1:])), "scalar slack baseline differs")
        # The other edges retain their respective minima in this very dual.
        ceiling=UPPER-lower+minimum
        kept = [(a,b) for a,b,small in cells if small<=ceiling]
        if not kept:
            return None
        if gap_hint is not None:
            for (_,left),(right,_) in zip(kept,kept[1:]):
                if right>left and right-left>=max(left-kept[0][0],kept[-1][1]-right):
                    cut=branch._dyadic_between(left,right,(right+left)/2)
                    if cut is not None:
                        candidate=right-left,len(tightened),cut
                        if best_gap is None or candidate>best_gap:
                            best_gap=candidate
        tightened.append((kept[0][0], kept[-1][1]))
    if best_gap is not None:
        gap_hint.extend(best_gap[1:])
    if slack_rows is not None:
        slack_rows.append((coefficients,minima,UPPER-lower))
    return tuple(tightened)


def with_dual_slack(model, slacks, *, check=False, link_energy=False, energy_domains=()):
    # The parent dual proves E >= lower + sum(g_e(q_e) - min_e).
    # Each g_e is exactly linear in the six existing lifted columns.
    require(not energy_domains or (link_energy and len(energy_domains)==len(slacks)),
            "cell energy bands lack their parent domains")
    rows = []
    absolute_floors=[]
    for index,(coefficients, minima, budget) in enumerate(slacks):
        first = len(rows)
        total = {}
        gain=F(0)
        for e, (raw, minimum) in enumerate(zip(coefficients,minima,strict=True)):
            weights=tuple(map(F,raw))
            terms = dict(zip(base.morse_lift_columns(model,e),weights,strict=True))
            current=minimum
            if energy_domains:
                a,b=energy_domains[index][e]
                lo,hi=model.box[e]
                if lo<=b and a<=hi:
                    costs,den=curve_cost_grid(a,b,weights)
                    step=(b-a)/len(costs)
                    j=max(0,((lo-a)/step).__ceil__()-1) if step else 0
                    k=min(len(costs)-1,((hi-a)/step).__floor__()) if step else len(costs)-1
                    current=max(minimum,F(min(costs[j:k+1]),den))
            gain+=current-minimum
            rows.append(base.ExactRow({j:-w for j,w in terms.items()},-current,"dual_scalar_minimum"))
            for j,w in terms.items():
                total[j] = total.get(j,0)+w
        rows.append(base.ExactRow(total,sum(minima)+budget,"dual_scalar_sublevel"))
        if energy_domains:
            absolute_floors.append(UPPER-budget+gain)
        if check:
            identity = Counter(rows[-1].terms)
            for lower in rows[first:-1]:
                identity.update(lower.terms)
            require(not any(identity.values()) and budget>=0 and
                    sum(row.rhs for row in rows[first:])==budget-gain,
                    "pooled dual slacks do not sum to the sublevel budget")
    if link_energy:
        # The parent Lagrangian proves E >= L + excess on the full parent
        # sublevel. Its pooled row substituted U for E. Restore the actual
        # energy variable when minimizing in a child of that same domain.
        objective=sdp.energy_objective(model)
        if absolute_floors:
            rows.append(base.ExactRow({j:-v for j,v in objective.items()},-max(absolute_floors),"inherited_energy_lower"))
        budgets=[r for r in model.inequalities if r.tag=="parent_geometric_budget"]
        budgets.extend(r for r in rows if r.tag=="dual_scalar_sublevel")
        for row in budgets:
            linked=Counter(row.terms)
            linked.subtract(objective)
            rows.append(base.ExactRow(dict(linked),row.rhs-UPPER,"inherited_energy_lower"))
    return replace(model,inequalities=(*model.inequalities,*rows))


def force_chain_row(row):
    keys = ("cuts", "residuals", "proof", "curve_coefficients", "dual_slack_rows")
    return {k:row[k] for k in keys if k in row}


def replay_force_chain(instance, mask, bounds, rows, *, audit=None, extend=False, proposal=False, slacks=None):
    require(bool(rows), "empty force contraction chain")
    box = sdp.initial_box(instance, mask)
    best = None
    contracted = []
    slacks = [] if slacks is None else slacks
    require(not slacks, "unexpected starting dual slack")
    for idx, row in enumerate(rows):
        require(set(row)-{"curve_coefficients","dual_slack_rows"} == {"cuts","residuals","proof"} and type(row["residuals"]) is bool
                and ("dual_slack_rows" not in row or (idx>0 and row["dual_slack_rows"] is True))
                and set(row["cuts"])-{"area","force_squares","local_gram","seven_floors","moment_support"}
                    == {"rank","pair","lift"}, "invalid force contraction receipt")
        model = force_root_model(instance,mask,bounds,row["cuts"],row["residuals"],box)
        proof = row["proof"]
        last = idx+1 == len(rows)
        if model is None:
            require(last and proof is None and "curve_coefficients" not in row, "empty force contraction support")
            return None, None, contracted
        if row.get("dual_slack_rows"):
            model = with_dual_slack(model,slacks,check=not proposal)
        if audit is not None:
            audit(model)
        checker = sdp.certificate_bound if proposal else sdp.replay_certificate
        value = checker(model,proof)
        if proof["farkas"]:
            require(value>0 and last and "curve_coefficients" not in row, "invalid force-chain Farkas proof")
            return None, None, contracted
        if "curve_coefficients" in row:
            alternate, _ = curve_dual(model,proof,row["curve_coefficients"],replay=not proposal)
            value = max(value, alternate)
        best = value if best is None else max(best, value)
        if best > UPPER:
            require(last, "force chain continues past exclusion")
            return best, None, contracted
        if not last or extend:
            box = curve_support(model,proof,row["curve_coefficients"],replay=not proposal,slack_rows=slacks)
            require(box is not None, "unresolved force chain support")
            contracted.append(sum(before!=after for before,after in zip(model.box,box,strict=True)))
    return best, box, contracted


def force_chain_task(instance, seconds, rounds, mask):
    path = ARCHIVES/"force_chains"/f"{mask}.json.gz"
    if path.exists():
        rows = read_json(path)["rows"]
    else:
        root = read_json(ARCHIVES/"root_bounds"/f"{mask}.json.gz")
        initial = force_chain_row(root)
        if "curve_coefficients" not in initial:
            model = force_root_model(instance,mask,table_bounds(),initial["cuts"],initial["residuals"])
            initial["curve_coefficients"] = curve_dual(model,initial["proof"])[1]
        rows = [initial]
    bounds = table_bounds()
    for _ in range(rounds):
        slacks = []
        prior, box, changes = replay_force_chain(instance,mask,bounds,rows,extend=True,proposal=True,slacks=slacks)
        if box is None:
            return
        cuts = dict(rows[-1]["cuts"],area=True,seven_floors=selected_seven_floors(mask))
        best, leaf = prior, None
        for iteration in range(4):
            model = force_root_model(instance,mask,bounds,cuts,True,box)
            if model is not None:
                model = with_dual_slack(model,slacks)
            result = sdp.solve(model,seconds=seconds) if model is not None else None
            proof = result.certificate if result is not None else None
            row = {"cuts":cuts,"residuals":True,"proof":proof,"dual_slack_rows":True}
            if model is None or (proof and proof["farkas"]):
                best, leaf = None, row
                break
            if proof:
                alternate, cs = curve_dual(model,proof)
                value = max(alternate,result.lower)
                if value > best:
                    best, leaf = value, dict(row,curve_coefficients=cs)
                if best > UPPER:
                    break
            if iteration==3 or result.primal is None:
                break
            cuts = {**cuts, "local_gram":[*cuts.get("local_gram",[]),*propose_local_gram(model,result.primal)],
                    "pair":[*cuts["pair"],*base.propose_pair_moment_rows(model,result.primal)],
                    "lift":[*cuts["lift"],*base.propose_morse_lift_rows(model,result.primal)],
                    "rank":[*cuts["rank"],*sdp.spectral_cuts(model,result.primal,limit=3)]}
        if leaf is None:
            return
        rows = [*rows,leaf]
        path.parent.mkdir(exist_ok=True)
        write_json(path,{"rows":rows,"floor":None if best is None else str(base.round_down(best))})
        print(f"force chain graph={mask} rounds={len(rows)-1} reduced_edges={changes[-1]} "
              f"floor={None if best is None else float(best)}",flush=True)
        if best is None or best>UPPER:
            return


@lru_cache(maxsize=4)
def shell_histogram_profile(instance,count):
    row=read_json(ARCHIVES/"long_pair_counts.json.gz")["rows"][count]
    require(row["kind"]=="moment","shell has no histogram dual")
    terms=[]
    outer,_=diameter_histogram(instance,count)
    value=colored_floor(instance,0,outer,row["proof"],histogram=count,marginal_terms=terms)
    require(value==F(row["floor"]),"histogram profile bound differs")
    return value,terms


@lru_cache(maxsize=16)
def native_profile(instance,mask,name):
    """E >= floor + sum_e [w V(q_e)+t vir(q_e)-P_e(q_e)-minimum_e]."""
    if name.startswith("shell_histogram_"):
        shell=int(name.removeprefix("shell_histogram_"))
        require(mask==0 and name==f"shell_histogram_{shell}" and 0<shell<1<<EDGE_COUNT,
                "invalid shell histogram profile")
        count=shell.bit_count()
        floor,terms=shell_histogram_profile(instance,count)
        require(len(terms)==2 and terms[0][1][1]==terms[1][1][0],"incomplete histogram intervals")
        edges={}
        for e in range(EDGE_COUNT):
            orbit,domain,p,w,t,minimum=terms[(shell>>e)&1]
            require(len(orbit)==EDGE_COUNT,"histogram orbit does not cover all distances")
            edges[e]=(domain,tuple(c/EDGE_COUNT for c in p),F(w)/EDGE_COUNT,t/EDGE_COUNT,minimum/EDGE_COUNT)
        return floor,edges
    require(name in (f"{mask}.moment_floor.json.gz",f"{mask}.angular_floor.json.gz"),
            "invalid native profile archive")
    proof=read_json(ARCHIVES/name)
    terms=[]
    support=sdp.initial_box(instance,mask)
    rounds=proof.get("extrema_rounds",0)
    if rounds:
        history=read_json(ARCHIVES/f"{mask}.extrema.json.gz")
        require(type(rounds) is int and 0<rounds<=len(history) and history[rounds-1]["box"] is not None,
                "profile lacks its certified graph-wide extremal support")
        support=tuple(tuple(map(F,b)) for b in history[rounds-1]["box"])
    value=colored_floor(instance,mask,support,proof,marginal_terms=terms)
    require(value==F(proof["floor"]),"profile floor differs from certificate")
    return value,labeled_profile_terms(terms)


def labeled_profile_terms(terms):
    edges={}
    for orbit,domain,p,w,t,minimum in terms:
        n=len(orbit)
        for e in orbit:
            edges[e]=(domain,tuple(c/n for c in p),F(w)/n,t/n,minimum/n)
    return edges


def contains_cell(domain,cell):
    return all(l<=a<=b<=h for (l,h),(a,b) in zip(domain,cell,strict=True))


def select_fixed_profile(instance,mask,cell,name):
    archive=f"{mask}.moment_cover.json.gz"
    if name!=f"{mask}.moment_floor.json.gz" or not (ARCHIVES/archive).is_file():
        return name
    _,records=graph_cover_records(instance,mask,"fixed")
    for i,(domain,_,leaf) in enumerate(records):
        if "slack_parent" not in leaf["proof"] and contains_cell(domain,cell):
            return f"{archive}#{i}"
    return name


@lru_cache(maxsize=8)
def fixed_profile_data(instance,mask,index):
    source,records=graph_cover_records(instance,mask,"fixed")
    require(0<=index<len(records),"fixed marginal source outside its cover")
    domain,mean,leaf=records[index]
    proof=leaf["proof"]
    require(mean is None and not {"slack_parent","maximum_edge","order_products"}.intersection(proof),
            "fixed marginal source has additional premises")
    terms=[]
    value=colored_floor(source,mask,domain,proof,marginal_terms=terms)
    require(value==F(leaf["floor"]),"fixed marginal differs from its certified floor")
    return domain,value,labeled_profile_terms(terms)


def scoped_native_profile(instance,mask,name,cell):
    if "#" not in name:
        return native_profile(instance,mask,name)
    archive,_,raw=name.partition("#")
    require(archive==f"{mask}.moment_cover.json.gz" and raw.isdecimal() and str(int(raw))==raw,
            "invalid fixed marginal source")
    domain,floor,edges=fixed_profile_data(instance,mask,int(raw))
    require(contains_cell(domain,cell),"receiving cell crosses the certified profile boundary")
    return floor,edges


def fit_marginal_polynomial(domain,polynomial,lo,hi):
    import numpy as np
    q=np.linspace(float(lo),float(hi),65)
    u=np.exp(3*(1-np.sqrt(q)))
    g=(u*u-u)/np.sqrt(q)
    x=(q-float(domain[0]))/float(domain[1]-domain[0])
    values=np.polynomial.polynomial.polyval(x,list(map(float,polynomial)))
    features=np.column_stack((np.ones(len(q)),q,q*q,u,u*u,g,q*g))
    coeff=np.linalg.lstsq(features,values,rcond=1e-7)[0][1:]
    return [round(float(v)*2**20) for v in coeff]


@lru_cache(maxsize=2048)
def marginal_polynomial_majorant(domain,p,lo,hi,params):
    """Certify P(q) <= C + params . (q,q²,u,u²,gamma,tau) by the chord error."""
    a,b=domain
    require(a<=lo<=hi<=b and len(params)==6 and all(type(c) is int for c in params),
            "invalid profile projection")
    c=[F(k,2**20) for k in params]
    second=[k*(k-1)*v/(b-a)**2 for k,v in enumerate(p) if k>=2]
    def horner(poly,x):
        v=0
        for coeff in reversed(poly):
            v=v*x+coeff
        return v
    ceiling=None
    for k in range(4):
        l,h=lo+(hi-lo)*F(k,4),lo+(hi-lo)*F(k+1,4)
        samples,curvatures,error=base.morse_lift_grid(POTENTIAL,l,h)
        xs=[(l-a+(h-l)*F(j,len(curvatures)))/(b-a) for j in range(len(samples))]
        endpoints=[horner(p,x)-sum(w*v[w<0] for w,v in zip(c,sample,strict=True))
                   for x,sample in zip(xs,samples,strict=True)]
        for j,curve in enumerate(curvatures):
            pp=horner(second,Interval.rational(xs[j],xs[j+1]))
            lower=(pp.bounds()[0] if isinstance(pp,Interval) else pp)-sum(w*v[w>0] for w,v in zip(c,curve,strict=True))
            cap=max(endpoints[j:j+2])-error*min(F(0),lower)
            ceiling=cap if ceiling is None else max(ceiling,cap)
    return F((ceiling*2**32).__ceil__(),2**32)


@lru_cache(maxsize=16)
def profile_degree(path,version):
    return read_json(path)["degree"]


@lru_cache(maxsize=8)
def scalar_factor_blocks(path,version):
    proof=read_json(path)
    require(proof["degree"]==4,"quadratic scalar tangent requires fourth-degree moments")
    labels={moment_code(m):j for j,m in enumerate(quadratic_monomials())}
    blocks=[]
    for block in proof["squares"]:
        if block["kind"]=="scalar":
            basis=[[(labels[k],c) for k,c in polynomial] for polynomial in block["basis"]]
            blocks.append((basis,block["factors"]))
    return proof["scale"],blocks


@lru_cache(maxsize=1)
def quadratic_monomials():
    return ((),*((e,) for e in range(EDGE_COUNT)),*combinations_with_replacement(range(EDGE_COUNT),2))


@lru_cache(maxsize=16)
def fragment_marginals(instance,code):
    archive=read_json(ARCHIVES/"seven_moment_fragments.json.gz")["fragments"]
    require(str(code) in archive and "proof" in archive[str(code)],"missing unconditional fragment dual")
    row=archive[str(code)]
    child=replace(instance,n=7,is_stationary=False)
    terms=[]
    value=colored_floor(child,code,sdp.initial_box(child,code),row["proof"],marginal_terms=terms)
    require(value==F(row["floor"]) and row["mask"]==code,"different fragment marginal floor")
    costs={}
    for orbit,domain,p,w,t,minimum in terms:
        for e in orbit:
            costs[e]=domain,tuple(p),w,t,minimum,len(orbit)
    return value,costs


@lru_cache(maxsize=128)
def fragment_profile_embedding(mask,edges):
    labels=census.edges(7)
    index={p:i for i,p in enumerate(labels)}
    raw=sum(((mask>>e)&1)<<j for j,e in enumerate(edges))
    code=census.canonical(7,raw)[0]
    for perm in permutations(range(7)):
        image=tuple(index[tuple(sorted((perm[i],perm[j])))] for i,j in labels)
        if all(((raw>>j)&1)==((code>>k)&1) for j,k in enumerate(image)):
            return code,image
    raise ValueError("missing fragment relabeling")


@lru_cache(maxsize=4096)
def fragment_cell_excess(domain,p,w,t,minimum,n,lo,hi):
    a,b=max(lo,domain[0]),min(hi,domain[1])
    require(domain[0]<=lo<=hi<=domain[1],"fragment profile outside its physical interval")
    if (a,b)==domain:
        return F(0)
    if a==b:
        x=(a-domain[0])/(domain[1]-domain[0])
        q=Interval.rational(a)
        lower=(w*POTENTIAL.energy_interval(q)+t*POTENTIAL.virial_interval(q)).bounds()[0]-sum(v*x**k for k,v in enumerate(p))
    else:
        lower=marginal_floor(a,b,subinterval_polynomial(p,domain,(a,b)),w,t)
    return max(F(0),(lower-minimum)/n)


@lru_cache(maxsize=4096)
def fragment_quadratic_majorant(domain,p,lo,hi):
    """Certify a quadratic upper support of the parent polynomial on this edge."""
    require(domain[0]<=lo<=hi<=domain[1],"fragment projection outside its interval")
    if lo==hi:
        x=(lo-domain[0])/(domain[1]-domain[0])
        return sum(c*x**j for j,c in enumerate(p)),F(0),F(0)
    local=list(subinterval_polynomial(p,domain,(lo,hi)))
    local.extend([F(0)]*max(0,3-len(local)))
    left,right=local[0],sum(local)
    mid=sum(c/2**j for j,c in enumerate(local))
    b,c=4*mid-3*left-right,2*(left+right-2*mid)
    residual=local.copy()
    residual[0]-=left
    residual[1]-=b
    residual[2]-=c
    degree=len(residual)-1
    # Bernstein basis functions are nonnegative and sum to one.
    bound=F(0)
    for i in range(8):
        piece=subinterval_polynomial(residual,(F(0),F(1)),(F(i,8),F(i+1,8)))
        bound=max(bound,*(sum(piece[j]*F(comb(k,j),comb(degree,j)) for j in range(k+1))
                          for k in range(degree+1)))
    c/= (hi-lo)**2
    b/= hi-lo
    coefficients=left+bound-b*lo+c*lo**2,b-2*c*lo,c
    # All physical q are positive, so upward rounding preserves the majorant.
    return tuple(F((x*2**32).__ceil__(),2**32) for x in coefficients)


def with_fragment_costs(model,*,profiles=False):
    """Apply conditional heptamer bounds to each actual vertex deletion."""
    source=instance_from_setup(read_json(SETUP))
    available=proved_fragment_profiles()
    rows=[]
    for _,code,edges in induced(N,model.weak_mask,(7,)):
        if str(code) not in available:
            continue
        label,image=fragment_profile_embedding(model.weak_mask,edges)
        require(label==code,"fragment profile graph mismatch")
        floor,costs=fragment_marginals(source,code)
        gain=F(0)
        if profiles!="quadratic_chord":
            gain=sum(fragment_cell_excess(*costs[j],*model.box[e]) for e,j in zip(edges,image,strict=True))
        if profiles:
            projected=Counter()
            rhs=-floor
            for e,j in zip(edges,image,strict=True):
                domain,p,w,t,minimum,n=costs[j]
                a,b,c=fragment_quadratic_majorant(domain,p,*model.box[e])
                if profiles=="quadratic_chord":
                    # The same quadratic majorant also bounds the separate
                    # fragment excess using the certified Morse chord grid.
                    lower=curve_piece_floor(*model.box[e],(-b,-c,-2*w,w,F(0),t))-a
                    gain+=max(F(0),(lower-minimum)/n)
                rhs+=(a+minimum)/n
                q,qq,_,_,_,tau=base.morse_lift_columns(model,e)
                projected[q]-=b/n
                projected[qq]-=c/n
                projected[tau]+=t/n
                for col,v in sdp._energy_terms(model.variables,e):
                    projected[col]+=(F(w)/n-1)*v
            rows.append(base.ExactRow(dict(projected),rhs,"fragment_profile_energy"))
        if gain>0:
            terms={i:-v for e in edges for i,v in sdp._energy_terms(model.variables,e)}
            rows.append(base.ExactRow(terms,-floor-gain,"fragment_cell_energy"))
    return replace(model,inequalities=(*model.inequalities,*rows))


def profile_tangent_anchor(model,name,primal):
    _,edges=scoped_native_profile(instance_from_setup(read_json(SETUP)),model.weak_mask,name,model.box)
    domains=[edges[e][0] for e in range(EDGE_COUNT)]
    means=[primal[j] for j in model.variables["s"]]
    unit=4096
    anchor=[unit]
    for q,(a,b) in zip(means,domains,strict=True):
        anchor.append(round(unit*(q-float(a))/float(b-a)))
    for (e,f),col in sdp._lift_indices(EDGE_COUNT).items():
        a,b=domains[e]
        c,d=domains[f]
        value=primal[model.variables["W"][col]]-float(a)*means[f]-float(c)*means[e]+float(a*c)
        anchor.append(round(unit*value/float((b-a)*(d-c))))
    return anchor


@lru_cache(maxsize=2)
def scalar_profile_metric(mask,path,version):
    """Exact matrix of the native dual's scalar sum of squares after orbit averaging."""
    scale,blocks=scalar_factor_blocks(path,version)
    mons=quadratic_monomials()
    size=len(mons)
    native=[[0]*size for _ in mons]
    for basis,factors in blocks:
        for factor in factors:
            poly=Counter()
            for w,row in zip(factor,basis,strict=True):
                if w:
                    for j,c in row:
                        poly[j]+=w*c
            terms=[(j,c) for j,c in sorted(poly.items()) if c]
            for k,(i,a) in enumerate(terms):
                for j,b in terms[:k+1]:
                    native[i][j]+=a*b
    group=loc._graph_actions(N,mask)
    lookup={mon:i for i,mon in enumerate(mons)}
    images=[tuple(lookup[tuple(sorted(p[e] for e in mon))] for mon in mons) for p in group]
    matrix=[[None]*size for _ in mons]
    for i in range(size):
        for j in range(i+1):
            if matrix[i][j] is not None:
                continue
            orbit={(max(p[i],p[j]),min(p[i],p[j])) for p in images}
            v=sum(native[k][l] for k,l in orbit)*(len(group)//len(orbit))
            for k,l in orbit:
                matrix[k][l]=matrix[l][k]=v
    return matrix,len(group)*scale**2


def project_profile_form(model,edges,coeff,den):
    """Substitute x=(q-a)/(b-a) into a polynomial of degree at most two."""
    terms=Counter()
    constant=F(coeff[0],den)
    lift=sdp._lift_indices(EDGE_COUNT)
    for m,w in zip(quadratic_monomials()[1:],coeff[1:],strict=True):
        if not w:
            continue
        e=m[0]
        a,b=edges[e][0]
        v=F(w,den)/(b-a)
        if len(m)==1:
            terms[model.variables["s"][e]]+=v
            constant-=v*a
        else:
            f=m[1]
            c,d=edges[f][0]
            v/=d-c
            terms[model.variables["W"][lift[e,f]]]+=v
            terms[model.variables["s"][e]]-=v*c
            terms[model.variables["s"][f]]-=v*a
            constant+=v*a*c
    return terms,constant


@lru_cache(maxsize=2)
def profile_pivots(mask,path,version):
    """Propose a low-dimensional projection; replay accepts any distinct columns."""
    import numpy as np
    matrix,den=scalar_profile_metric(mask,path,version)
    residual=np.asarray(matrix,dtype=float)/float(den)
    pivots=[]
    for _ in range(12):
        j=int(np.argmax(np.diag(residual)))
        if j in pivots or residual[j,j]<1.e-8:
            break
        pivots.append(j)
        col=residual[j].copy()
        residual-=np.outer(col,col)/col[j]
    return pivots


def profile_schur_forms(model,name,edges,pivots,anchor):
    require(name==f"{model.weak_mask}.moment_floor.json.gz" and
            len(set(pivots))==len(pivots) and all(type(j) is int and 0<=j<len(quadratic_monomials()) for j in pivots),
            "invalid scalar profile projection")
    matrix,den=scalar_profile_metric(model.weak_mask,ARCHIVES/name,(ARCHIVES/name).stat().st_mtime_ns)
    projected=[(matrix[j],1) for j in pivots]
    gram=[[F(matrix[i][j],den) for j in pivots] for i in pivots]
    if anchor is not None:
        require(len(anchor)==len(matrix) and anchor[0]==4096 and all(type(v) is int for v in anchor),
                "invalid profile projection anchor")
        at=[sum(v*w for v,w in zip(row,anchor,strict=True)) for row in matrix]
        cross=[F(at[j],4096*den) for j in pivots]
        for row,x in zip(gram,cross,strict=True):
            row.append(x)
        gram.append([*cross,F(sum(v*w for v,w in zip(at,anchor,strict=True)),4096**2*den)])
        projected.append((at,4096))
    # The block below is the Gram of the true polynomial factor vector
    # and its projections. Replacing its first diagonal by a larger
    # certified marginal slack preserves positive semidefiniteness.
    norm=[max(1,(4096*Interval.rational(row[i]).sqrt().bounds()[1]).__ceil__()) for i,row in enumerate(gram)]
    forms=[]
    for j,(row,scale) in enumerate(projected):
        terms,c=project_profile_form(model,edges,row,scale*den)
        forms.append(base.ExactRow({i:w*4096/norm[j] for i,w in terms.items()},c*4096/norm[j],"profile_projection"))
    tail=[base.ExactRow({},gram[i][j]*4096**2/(norm[i]*norm[j]),"profile_metric")
          for i,j in combinations_with_replacement(range(len(gram)),2)]
    return forms,tail


def scalar_profile_tangent(model,name,edges,anchor):
    """Recover omitted scalar squares using f² >= 2tf-t² before orbit averaging."""
    mons=quadratic_monomials()
    require(len(anchor)==len(mons) and anchor[0]==4096 and all(type(x) is int for x in anchor)
            and name==f"{model.weak_mask}.moment_floor.json.gz","unrelated scalar tangent")
    group=loc._graph_actions(N,model.weak_mask)
    scale,blocks=scalar_factor_blocks(ARCHIVES/name,(ARCHIVES/name).stat().st_mtime_ns)
    index={m:i for i,m in enumerate(mons)}
    unit=4096
    coeff=[0]*len(mons)
    for perm in group:
        image=[index[tuple(sorted(perm[e] for e in m))] for m in mons]
        values=[anchor[i] for i in image]
        for basis,factors in blocks:
            at=[sum(c*values[j] for j,c in row) for row in basis]
            weights=[0]*len(basis)
            for factor in factors:
                t=round(F(sum(v*w for v,w in zip(at,factor,strict=True)),scale))
                coeff[0]-=scale*t*t
                for j,w in enumerate(factor):
                    weights[j]+=2*unit*t*w
            for weight,row in zip(weights,basis,strict=True):
                for j,c in row:
                    coeff[image[j]]+=weight*c
    # Substitute normalized x_e=(q_e-a_e)/(b_e-a_e) into the affine
    # polynomial in the first and second moments.
    den=len(group)*scale*unit**2
    return project_profile_form(model,edges,coeff,den)


def with_native_profile(model,name,params=None,*,check=False,tangent=None,extra_groups=(),separate=None,schur=None):
    source=instance_from_setup(read_json(SETUP))
    require(model.instance.U<=source.U and model.instance.diameter<=source.diameter
            and replace(model.instance,U=source.U,diameter=source.diameter)==source,"unrelated profile instance")
    floor,edges=scoped_native_profile(source,model.weak_mask,name,model.box)
    proposing=params is None
    params=[] if proposing else params
    require(proposing or len(params)==EDGE_COUNT,"incomplete marginal projections")
    contributions=[]
    for e,(lo,hi) in enumerate(model.box):
        domain,p,w,t,minimum=edges[e]
        if proposing:
            params.append(fit_marginal_polynomial(domain,p,lo,hi))
        coeff=tuple(params[e])
        majorant=marginal_polynomial_majorant(domain,p,lo,hi,coeff)
        if check:
            for j in range(9):
                q=lo+(hi-lo)*F(j,8)
                x=(q-domain[0])/(domain[1]-domain[0])
                y=Interval.rational(q)
                u=POTENTIAL.u_interval(y)
                gamma=(u.square()-u)/y.sqrt()
                fields=(y,y.square(),u,u.square(),gamma,y*gamma)
                cap=majorant+sum((F(w,2**20)*v for w,v in zip(coeff,fields,strict=True)),loc.ZERO)
                require(cap.bounds()[1]>=sum(v*x**k for k,v in enumerate(p)),
                        "profile projection below its scalar polynomial")
        offset=majorant+minimum
        lifted=[-F(k,2**20) for k in coeff]
        lifted[2]-=2*w
        lifted[3]+=w
        lifted[5]+=t
        contributions.append((offset,dict(zip(base.morse_lift_columns(model,e),lifted,strict=True))))
    if separate is not None:
        primal,selected=separate
        selected.extend(e for e,(offset,entry) in enumerate(contributions)
                        if sum(float(v)*primal[j] for j,v in entry.items())>float(offset))
    # The unprojected marginal excess is nonnegative on every individual
    # edge. Any subset of the projected excesses therefore also bounds E-floor.
    groups={tuple(range(EDGE_COUNT)),*edge_orbits(model.weak_mask)}
    pairs=census.edges(N)
    groups.update(tuple(e for e,p in enumerate(pairs) if vertex not in p) for vertex in range(N))
    for chosen in extra_groups:
        require(chosen==sorted(set(chosen)) and all(type(e) is int and 0<=e<EDGE_COUNT for e in chosen),
                "invalid native marginal subset")
        groups.add(tuple(chosen))
    tangent_groups={tuple(range(EDGE_COUNT)),*map(tuple,extra_groups)}
    tangent_row=scalar_profile_tangent(model,name,edges,tangent) if tangent is not None else None
    cones=[]
    projected=profile_schur_forms(model,name,edges,*schur) if schur is not None else None
    rows=[]
    for group in sorted(groups):
        terms=Counter({j:-v for j,v in sdp.energy_objective(model).items()})
        rhs=-floor
        for e in group:
            offset,entry=contributions[e]
            rhs+=offset
            terms.update(entry)
        rows.append(base.ExactRow(dict(terms),rhs,"native_marginal_budget"))
        if projected is not None and group in tangent_groups:
            forms,tail=projected
            head=base.ExactRow({j:-v for j,v in terms.items()},rhs,"native_projection_slack")
            cones.append(sdp.PSDConeSpec("compression",len(forms)+1,(head,*forms,*tail)))
        if tangent_row is not None and group in tangent_groups:
            addition,constant=tangent_row
            terms.update(addition)
            rows.append(base.ExactRow(dict(terms),rhs-constant,"native_geometric_budget"))
    return replace(model,inequalities=(*model.inequalities,*rows),psd_cones=(*model.psd_cones,*cones)),params


def with_cell_tangent(model,name,params,anchor):
    projected,_=with_native_profile(model,name,params,tangent=anchor)
    row,=(r for r in projected.inequalities[len(model.inequalities):] if r.tag=="native_geometric_budget")
    return replace(model,inequalities=(*model.inequalities,row))


def partition_premises(instance, mask, rounds, bounds, *, audit=None):
    """Replay any inherited scalar budgets on the ordered graph's whole root."""
    box = sdp.initial_box(instance,mask)
    slacks = []
    cuts = {"rank":[],"pair":[],"lift":[],"area":True}
    if rounds:
        rows = read_json(ARCHIVES/"force_chains"/f"{mask}.json.gz")["rows"]
        require(type(rounds) is int and 0<rounds<=len(rows),"invalid force chain prefix")
        _,box,_ = replay_force_chain(instance,mask,bounds,rows[:rounds],extend=True,
                                     proposal=audit is None,audit=audit,slacks=slacks)
        require(box is not None,"partition follows a closed chain")
        cuts = dict(rows[rounds-1]["cuts"],area=True)
    return box,slacks,cuts


def partition_threshold(instance,box,tree,mode):
    if "conditional" not in tree:
        return instance,box
    threshold=F(tree.get("domain_ceiling",tree["threshold"]))
    require(mode=="force" and tree["conditional"] is True and F(tree["threshold"])<=threshold<instance.U,
            "invalid conditional partition")
    # E <= threshold gives stronger complement budgets on every deletion,
    # and a shorter diameter by the same two-endpoint bound as at U.
    from Conjectures.MorseAnd2DLJ.m8_engine.core.separation import exact_diameter
    diameter=exact_diameter(N,POTENTIAL,threshold,LOWER[7],LOWER[6])
    if diameter is not None:
        box=tuple((a,min(b,diameter**2)) for a,b in box)
    return replace(instance,U=threshold),box


def partition_force_model(instance,mask,box,bounds,slacks,cuts,*,check=False):
    if any(a>b for a,b in box):
        return None
    model = force_root_model(instance,mask,bounds,cuts,True,box)
    return None if model is None else with_dual_slack(model,slacks,check=check)


def profile_root(setup,mask,seconds):
    inst=instance_from_setup(setup)
    sources=[]
    for suffix in ("moment_floor","angular_floor"):
        path=ARCHIVES/f"{mask}.{suffix}.json.gz"
        if path.is_file():
            row=read_json(path)
            if not row.get("extrema_rounds"):
                sources.append((F(row["floor"]),path.name))
    if not sources:
        print(f"graph={mask} lacks an unconditional moment profile",flush=True)
        return
    old,name=max(sources)
    initial=read_json(ARCHIVES/"root_bounds"/f"{mask}.json.gz")
    if initial["floor"] is None or F(initial["floor"])>UPPER:
        return
    cuts=dict(initial["cuts"],area=True,seven_floors=selected_seven_floors(mask))
    model=force_root_model(inst,mask,table_bounds(),cuts,True)
    if model is None:
        return
    model,params=with_native_profile(model,name)
    result=sdp.solve(model,seconds=seconds)
    if result.certificate is None:
        return
    row={"source":name,"cuts":cuts,"params":params,"dual":result.certificate}
    value=None
    if not result.certificate["farkas"]:
        value=result.lower
        alternate,cs=curve_dual(model,result.certificate)
        if alternate>value:
            value=alternate
            row["curve_coefficients"]=cs
    row["floor"]=None if value is None else str(base.round_down(value))
    print(f"graph={mask} combined profile floor={None if value is None else float(value)}",flush=True)
    # Publish only improvements over the existing exact root and moment bounds.
    path=ARCHIVES/"profile_roots"/f"{mask}.json.gz"
    if path.is_file():
        previous=read_json(path)["floor"]
        if previous is None:
            return
        old=max(old,F(previous))
    if value is None or base.round_down(value)>max(old,F(initial["floor"])):
        path.parent.mkdir(exist_ok=True)
        write_json(path,row)


def partition_children(mask,box,row,mode,rounds):
    e,cut=row["split"]
    cut=F(cut)
    left,right=loc._child_boxes(box,e,cut)
    if "orbit_maximum" in row:
        require(mode=="colored" and rounds==0 and row["orbit_maximum"] is True,
                "invalid use of graph symmetry on an ordered domain")
        # Only relabel by a symmetry of both the physical graph and this cell.
        # Either all members are below the cut, or the largest can be put at e.
        kinds={interval:i for i,interval in enumerate(sorted(set(box)))}
        colors=tuple(kinds[interval] for interval in box)
        orbit={p[e] for p in loc._graph_actions(N,mask) if all(colors[p[j]]==c for j,c in enumerate(colors))}
        left=tuple((a,cut) if j in orbit else (a,b) for j,(a,b) in enumerate(box))
    return left,right


def partition_tag(mask,box):
    base_tag=coarse_graph_tag(mask)
    # Mark a nonuniform edge orbit. A smaller averaging group retains the
    # correlation between that edge's interval and the neighboring distances.
    for orbit in edge_orbits(base_tag):
        if len({box[e] for e in orbit})<=1:
            continue
        counts=Counter(box[e] for e in orbit)
        e=min(orbit,key=lambda j:counts[box[j]])
        trial=base_tag^(1<<e)
        if len(loc._graph_actions(N,trial))>=96:
            return trial
    return base_tag


def restricted_chain_floor(box,slack):
    coefficients,minima,budget=slack
    lower=UPPER-budget
    for (a,b),raw,minimum in zip(box,coefficients,minima,strict=True):
        coeff=tuple(map(F,raw))
        mid=(a+b)/2
        bound=min(curve_piece_floor(a,mid,coeff),curve_piece_floor(mid,b,coeff))
        lower+=max(F(0),bound-minimum)
    return lower


@lru_cache(maxsize=256)
def native_excess_bins(domain,p,w,t,minimum):
    a,b=domain
    grid=[a+(b-a)*F(i,64) for i in range(65)]
    return tuple((l,h,fragment_cell_excess(domain,p,w,t,minimum,1,l,h))
                 for l,h in zip(grid,grid[1:]))


def contract_native_sublevel(instance,mask,box,floor,edges,*,gap_hint=None):
    """Pool the exact native marginal excesses on the receiving energy sublevel."""
    allowed=instance.U-floor
    if allowed<0:
        return None
    bins=[]
    for e,(a,b) in enumerate(box):
        options=[(max(a,l),min(b,h),v) for l,h,v in native_excess_bins(*edges[e]) if a<=h and l<=b]
        if not options:
            return None
        bins.append(options)
    minima=[min(v for _,_,v in row) for row in bins]
    spare=allowed-sum(minima)
    if spare<0 or any(radial_conflict(box,bins,allowed,k) for k in range(1,5)):
        return None
    reduced=[]
    order=sdp.order_chain(N,mask)
    ordered_followers=Counter(i for i,_ in order)
    best=None
    for e,(row,minimum) in enumerate(zip(bins,minima,strict=True)):
        kept=[(l,h) for l,h,v in row if v<=spare+minimum]
        a,b=kept[0][0],kept[-1][1]
        reduced.append((a,b))
        if gap_hint is not None:
            for (_,l),(h,_) in zip(kept,kept[1:]):
                if h>l:
                    # Splitting an ordered orbit maximum can move all its
                    # followers into the lower set of certified distance bands.
                    score=(h-l)*(1+ordered_followers[e])/(b-a)
                    if best is None or score>best[0]:
                        best=score,e,l,h
    if best is not None:
        _,e,l,h=best
        cut=branch._dyadic_between(l,h,(l+h)/2)
        if cut is not None:
            gap_hint.extend((e,cut))
    return loc._clip_order(tuple(reduced),order)


def partition_profile_model(inst,mask,box,bounds,slacks,cuts,name,params=None,*,check=False,native_sublevel=False,native_pivots=None,gap_hint=None):
    require(native_pivots is None or (native_sublevel and isinstance(native_pivots,list)),"projection lacks a native sublevel")
    floor,edges=native_profile(instance_from_setup(read_json(SETUP)),mask,name)
    box=tuple((max(a,edges[e][0][0]),min(b,edges[e][0][1])) for e,(a,b) in enumerate(box))
    if native_sublevel:
        if any(a>b for a,b in box):
            return None,None
        box=contract_native_sublevel(inst,mask,box,floor,edges,gap_hint=gap_hint)
        if box is None:
            return None,None
    model=partition_force_model(inst,mask,box,bounds,slacks,cuts,check=check)
    if model is None:
        return None,None
    require(not check or isinstance(params,list),"missing inherited marginal coefficients")
    return with_native_profile(model,name,params,check=check,extra_groups=([],) if native_sublevel else (),
                               schur=(native_pivots,None) if native_pivots else None)


def publish_partition_subtrees(mask,mode,roots,*,projected=False,threshold=UPPER):
    suffix = f"_{threshold.numerator}_{threshold.denominator}" if projected and threshold<UPPER else ""
    if projected:
        suffix += "_projected"
    checkpoint=CHECKPOINTS/f"partition_{mode}_{mask}{suffix}.json.gz"
    tree=read_json(checkpoint)
    nodes=tree["nodes"]
    for part in checkpoint.with_suffix("").with_suffix(".parts").glob("*.json.gz"):
        key=part.name.removesuffix(".json.gz")
        row=read_json(part)
        require(key not in nodes or nodes[key]==row,"conflicting partition subtrees")
        nodes[key]=row
    selected={}
    complete=[]
    for root in sorted(set(roots)):
        require(type(root) is int and root>=0,"invalid partition subtree root")
        part={}
        pending=[root]
        while pending:
            i=pending.pop()
            row=nodes.get(str(i))
            if row is None:
                break
            part[str(i)]=row
            if "split" in row:
                pending.extend((2*i+1,2*i+2))
        else:
            i=root
            while i:
                i=(i-1)//2
                require("split" in nodes[str(i)],"unreachable partition subtree")
                part[str(i)]=nodes[str(i)]
            selected.update(part)
            complete.append(root)
    if complete:
        path=ARCHIVES/"partition_prefixes"/f"{mask}.{mode}.{min(complete)}_{len(selected)}.json.gz"
        record=dict(tree,nodes=selected,closed_roots=complete)
        path.parent.mkdir(exist_ok=True)
        if path.is_file():
            require(read_json(path)==record,"conflicting partition prefix")
        else:
            write_json(path,record)
    print(f"{mode} graph={mask} closed subtrees={complete}",flush=True)


def partition_tree(setup,mask,mode,seconds,budget,wall,threshold=UPPER,*,shell_cuts=False,inherit=False,breadth=False,seed_floor=None,rank_cuts=False,source_ceiling=None,subtree=None,cell_marginals=False,geometric_budget=False,force_cells=False,
                   sparse_sextic=False,geometry=False,cover=None,paired=False,moment_options=None,cell_rays=False,projected=None):
    """Split the ordered physical domain. Moment duals may use a coarser group."""
    from collections import deque
    inst = instance_from_setup(setup)
    bounded=threshold<UPPER
    moment_options=dict(moment_options or {})
    if rank_cuts:
        moment_options["rank_cuts"]=True
    directory="partition_floors" if bounded else "partitions"
    tag_suffix=f"_{threshold.numerator}_{threshold.denominator}" if bounded else ""
    path = ARCHIVES/directory/f"{mask}.{mode}.json.gz"
    if bounded and path.is_file() and F(read_json(path)["threshold"])<threshold:
        path=path.with_name(f"{mask}.{mode}.{threshold.numerator}_{threshold.denominator}.json.gz")
    if bounded and mode=="force":
        tag_suffix+="_conditional"
        if inherit:
            tag_suffix+="_marginals"
        if geometry and geometric_budget:
            tag_suffix+="_native_projected"
    if source_ceiling is not None:
        require(mode=="force" and threshold<source_ceiling<UPPER,"invalid larger conditional premise")
        tag_suffix+=f"_from_{source_ceiling.numerator}_{source_ceiling.denominator}"
    checkpoint=CHECKPOINTS/f"partition_{mode}_{mask}{tag_suffix}.json.gz"
    if projected:
        require(mode=="colored" and mask!=setup["candidate"] and subtree is None and not force_cells,
                "projected partition requires a non-candidate colored root")
        checkpoint=CHECKPOINTS/f"partition_colored_{mask}{tag_suffix}_projected.json.gz"
    elif sparse_sextic:
        dedicated=CHECKPOINTS/f"partition_{mode}_{mask}{tag_suffix}_sextic.json.gz"
        # An existing tree keeps its original domain and all completed cells.
        # A fresh ordered-root partition has its own checkpoint.
        if dedicated.is_file() or not checkpoint.is_file():
            checkpoint=dedicated
    if path.exists() and (not bounded or F(read_json(path)["threshold"])>=threshold):
        return
    seed_nodes={}
    if seed_floor is not None:
        require(mode=="force" and not inherit and seed_floor<threshold<UPPER,"invalid seed floor")
        seeds=[read_json(p) for p in sorted((ARCHIVES/"partition_floors").glob(f"{mask}.force*.json.gz"))]
        seed,=[row for row in seeds if row.get("conditional") and F(row["threshold"])==seed_floor]
        seed_nodes=seed["nodes"]
    if checkpoint.exists():
        tree = read_json(checkpoint)
        if projected:
            require(tree.get("projected_forces") is True and tree["rounds"]==0 and
                    F(tree.get("threshold",UPPER))==threshold,"different projected partition checkpoint")
    elif projected:
        tree = {"rounds":0,"seven_floors":{},"projected_forces":True,"nodes":{}}
        if bounded:
            tree["threshold"]=str(threshold)
    elif source_ceiling is not None:
        tag=f"_{source_ceiling.numerator}_{source_ceiling.denominator}_conditional"
        source=CHECKPOINTS/f"partition_force_{mask}{tag}.json.gz"
        tree=read_json(source)
        require(tree.get("conditional") is True and F(tree["threshold"])==source_ceiling,
                "checkpoint has a different conditional premise")
        tree=dict(tree,threshold=str(threshold),domain_ceiling=str(source_ceiling))
    elif seed_nodes:
        tree=dict(seed,threshold=str(threshold),nodes={})
    else:
        chain = ARCHIVES/"force_chains"/f"{mask}.json.gz"
        rows = read_json(chain)["rows"] if chain.exists() else []
        tree = {"rounds":len(rows),"seven_floors":selected_seven_floors(mask),"nodes":{}}
        if bounded:
            tree["threshold"]=str(threshold)
            if mode=="force":
                tree["conditional"]=True
        root_bound=ARCHIVES/"root_bounds"/f"{mask}.json.gz"
        if mode=="force" and not rows and root_bound.is_file():
            tree["root_cuts"]=read_json(root_bound)["cuts"]
        if sparse_sextic and geometry and root_bound.is_file() and "curve_coefficients" in read_json(root_bound):
            tree["ordered_force_root"]=True
    external=None
    bounds = table_bounds()
    root,slacks,cuts = partition_premises(inst,mask,tree["rounds"],bounds)
    if "ordered_force_root" in tree:
        require(mode=="colored" and tree["ordered_force_root"] is True,"unrelated ordered force partition")
        ordered,external=ordered_force_budget(inst,mask,False)
        require(ordered is not None,"use the physical root to record an empty force budget")
        root=tuple((max(a,l),min(b,h)) for (a,b),(l,h) in zip(root,ordered,strict=True))
    inst,root=partition_threshold(inst,root,tree,mode)
    cuts = dict(tree.get("root_cuts",cuts),area=True,seven_floors=tree["seven_floors"])
    nodes = tree["nodes"]
    parts=checkpoint.with_suffix("").with_suffix(".parts")
    if parts.is_dir():
        for part in parts.glob("*.json.gz"):
            key=part.name.removesuffix(".json.gz")
            item=read_json(part)
            require(str(int(key))==key and (key not in nodes or nodes[key]==item),"conflicting partition cell")
            nodes[key]=item
    def persist(key):
        if subtree is None:
            write_json(checkpoint,tree)
        else:
            parts.mkdir(exist_ok=True)
            path=parts/f"{key}.json.gz"
            require(not path.exists(),"partition cell has another writer")
            write_json(path,nodes[key])
    start,cell=0,root
    root_order=sdp.order_chain(N,mask) if mode=="force" else ()
    if subtree is not None:
        require(type(subtree) is int and subtree>=0 and mode=="force","invalid partition subtree")
        for bit in bin(subtree+1)[3:]:
            row=nodes[str(start)]
            if "parent_support" in row:
                cell=tuple(tuple(map(F,b)) for b in row["parent_support"]["box"])
            cell=partition_children(mask,cell,row,mode,tree["rounds"])[int(bit)]
            start=2*start+1+int(bit)
    pending = deque([(start,cell,root_order)])
    ray_cache={}
    end = monotonic()+wall
    made = 0
    if sparse_sextic and force_cells and geometric_budget and subtree is None:
        source=graph_cover_kind(mask)
        frontier=[(start,cell)] if source is not None else []
        removed=[]
        while frontier and made<budget and monotonic()<end and not stopping():
            index,sub=frontier.pop()
            key=str(index)
            row=nodes.get(key)
            if row is None:
                if graph_cover_support(inst,mask,sub,source,False) is None:
                    nodes[key]={"exhausted_graph_cover":source}
                    removed.append(index)
                    made+=1
                continue
            if "split" in row:
                if "parent_support" in row:
                    sub=tuple(tuple(map(F,b)) for b in row["parent_support"]["box"])
                children=partition_children(mask,sub,row,mode,tree["rounds"])
                frontier.extend((2*index+1+j,child) for j,child in enumerate(children))
        if removed:
            write_json(checkpoint,tree)
            print(f"physical graph={mask} native_cover_closed={sorted(removed)}",flush=True)
    while pending:
        i,box,cell_order = pending.popleft() if breadth else pending.pop()
        key = str(i)
        if projected:
            # Children keep the stabilizer, maximum-edge comparisons and
            # marginal excess budget derived from their actual parent dual.
            cell = (box,*cell_order) if i else None
            costs = {}
            if key in nodes:
                row = nodes[key]
                graph,support,floor = check_projected_moment(inst,mask,bounds,row["moment"],
                        cell=cell,costs=costs,construction=True)
            else:
                remaining = end-monotonic()
                if made>=budget or stopping() or remaining<=0:
                    return
                result = projected_moment(inst,mask,bounds,min(seconds,remaining),projected,
                                          cell=cell,costs=costs)
                if result is None:
                    print(f"colored graph={mask} node={i} no finite projected dual",flush=True)
                    return
                proof,graph,support,floor,hint = result
                row = {"moment":proof}
                if floor is not None and floor<=threshold:
                    edge,cut = hint or loc._split(support)
                    row.update(split=[edge,str(cut)],orbit_maximum=True)
                nodes[key] = row
                persist(key)
                made += 1
                print(f"colored graph={mask} node={i} depth={(i+1).bit_length()-1} "
                      f"closed={'split' not in row} lower={None if floor is None else float(floor)}",flush=True)
            if "split" in row:
                children = projected_children(graph,support,floor,costs,row)
                pair = [(2*i+1+j,child,state) for j,(child,*state) in enumerate(children)]
                pending.extend(pair if breadth else reversed(pair))
            else:
                require(floor is None or floor>threshold,"unproved projected leaf")
            continue
        if key not in nodes:
            if made>=budget or stopping() or monotonic()>=end:
                return
            seed=seed_nodes.get(key,{})
            if "split" in seed:
                e,q=seed["split"]
                if box[e][0]<F(q)<box[e][1]:
                    nodes[key]={"split":[e,q]}
                    pending.append((i,box,cell_order))
                    continue
            hint = None
            leaf = None
            floor = None
            if mode=="force" and cell_marginals:
                for j in reversed(range(len(slacks))):
                    floor=restricted_chain_floor(box,slacks[j])
                    if floor>threshold:
                        nodes[key]={"chain_budget":j}
                        persist(key)
                        made+=1
                        print(f"force graph={mask} node={i} inherited lower={float(floor)}",flush=True)
                        break
                if key in nodes:
                    continue
            if mode=="colored" and not sparse_sextic and moment_options.get("envelope"):
                envelope=propose_radial_envelope(inst,mask,box,mask,labeled=True)
                if envelope is not None:
                    nodes[key]={"rank_envelope":envelope}
                    persist(key)
                    made+=1
                    print(f"colored graph={mask} node={i} rank_envelope",flush=True)
                    continue
            if sparse_sextic and force_cells and geometric_budget:
                require(mode in ("colored","force") and mask!=0 and threshold==UPPER,"unrelated fixed physical continuation")
                proof,used=fixed_shell_subtree(setup,mask,mask,checkpoint,cover,paired,box,i,cell_order,
                                              budget-made,end,seconds,moment_options=moment_options,cell_rays=cell_rays)
                if proof is None:
                    return
                nodes[key]={"ordered_force_cell":proof}
                persist(key)
                made+=max(1,used)
                continue
            if sparse_sextic:
                name=f"{mask}.moment_floor.json.gz"
                suggested=[]
                trial,floor=sextic_cell(setup,mask,box,geometry,cover,paired,seconds,
                                       name if inherit and (ARCHIVES/name).is_file() else None,
                                       inherited_profile=external,split_hint=suggested,
                                       template=sibling_moment(nodes,ray_cache,i) if cell_rays else None,
                                       **(moment_options or {}))
                if cell_rays:
                    remember_moment(ray_cache,i,trial)
                hint=suggested or None
                if trial is not None and (floor is None or floor>threshold):
                    leaf=trial
            elif force_cells:
                require(mask!=0 and threshold==UPPER,"force continuation needs a physical graph exclusion")
                proof=shell_force_root(inst,mask,box,seconds,physical=mask,profiles=inherit,split=True,
                                       inherited_order=cell_order,carry=cell_marginals)
                if "split" in proof:
                    leaf=proof
                    if mode=="colored" and not tree["rounds"] and "ordered_force_root" not in tree:
                        leaf["orbit_maximum"]=True
                else:
                    leaf={"ordered_force_cell":proof}
            elif mode=="force":
                profile={}
                band_hint=[]
                if inherit and (ARCHIVES/f"{mask}.moment_floor.json.gz").is_file():
                    name=f"{mask}.moment_floor.json.gz"
                    native_sublevel=bounded and geometric_budget and geometry
                    source=ARCHIVES/name
                    pivots=(profile_pivots(mask,source,source.stat().st_mtime_ns) if native_sublevel and
                            profile_degree(source,source.stat().st_mtime_ns)==4 else None)
                    model,params=partition_profile_model(inst,mask,box,bounds,slacks,cuts,name,
                                                         native_sublevel=native_sublevel,native_pivots=pivots,gap_hint=band_hint)
                    profile={"profile":[name,params]}
                    if pivots and model is not None:
                        profile["native_pivots"]=pivots
                    if native_sublevel:
                        profile["native_sublevel"]=True
                    if model is not None:
                        pairs=[[e,*row] for e,(a,b) in enumerate(colored_support(model.box))
                               for row in candidate_pair_quadratics(a,b)]
                        model=base.with_pair_moment_rows(model,pairs)
                        profile["cell_pairs"]=pairs
                else:
                    model = partition_force_model(inst,mask,box,bounds,slacks,cuts)
                if geometric_budget and model is not None:
                    model=with_fragment_costs(model,profiles="quadratic_chord")
                    profile["fragment_costs"]=True
                    profile["fragment_profiles"]="quadratic_chord"
                    frames=propose_tetra_frames(model.box)
                    if frames:
                        profile["tetra_frames"]=frames
                        model=with_tetra_frames(model,frames)
                if model is None:
                    leaf = {"empty":True}
                else:
                    if "dual" in seed and set(seed)<={"dual","curve_coefficients"}:
                        # Dual weights are proposals on the new model. Recompute
                        # the entire bound with the new ceiling and supports.
                        try:
                            proof=seed["dual"]
                            floor=sdp.certificate_bound(model,proof)
                            if "curve_coefficients" in seed:
                                floor,_=curve_dual(model,proof,seed["curve_coefficients"])
                            if floor>(0 if proof["farkas"] else threshold):
                                leaf=seed
                        except (ValueError,IndexError):
                            pass
                    if leaf is not None:
                        nodes[key]=leaf
                        persist(key)
                        made+=1
                        print(f"force graph={mask} node={i} reused lower={float(floor)}",flush=True)
                        continue
                    result = sdp.solve(model,seconds=seconds,ceiling=threshold)
                    proof = result.certificate
                    if proof:
                        floor = result.lower
                        if proof["farkas"] or floor>threshold:
                            leaf = {"dual":proof}
                        else:
                            floor,coeffs = curve_dual(model,proof)
                            if floor>threshold:
                                leaf = {"dual":proof,"curve_coefficients":coeffs}
                    if leaf is None and shell_cuts and result.primal is not None:
                        extra=shell_sdp_cuts(model,result.primal)
                        conditional=propose_conditional_gamma(model,result.primal) if inherit else []
                        anchor=None
                        if geometric_budget and "profile" in profile:
                            anchor=profile_tangent_anchor(model,name,result.primal)
                            model=with_cell_tangent(model,name,params,anchor)
                        if extra or conditional or anchor is not None:
                            model=replace(model,inequalities=(*model.inequalities,*(shell_sdp_row(model,*c) for c in extra),
                                                               *(conditional_gamma_row(model,*c) for c in conditional)))
                            result=sdp.solve(model,seconds=seconds,ceiling=threshold)
                            proof=result.certificate
                            if proof:
                                floor=result.lower
                                if proof["farkas"] or floor>threshold:
                                    leaf={"dual":proof,"shell_rank":extra}
                                else:
                                    floor,coeffs=curve_dual(model,proof)
                                    if floor>threshold:
                                        leaf={"dual":proof,"curve_coefficients":coeffs,"shell_rank":extra}
                                if leaf is not None and anchor is not None:
                                    leaf["profile_tangent"]=anchor
                                if leaf is not None and conditional:
                                    leaf["conditional_gamma"]=conditional
                    if leaf is None:
                        hint = band_hint or branch.k_choose_split(model,result.primal)
                if leaf is not None:
                    leaf.update(profile)
            else:
                tag = partition_tag(mask,box)
                outer,_ = mixed_orbit_domain(inst,tag,mask,box)
                geometry_hint=[]
                template=sibling_moment(nodes,ray_cache,i) if cell_rays else None
                proof = construct_colored_moment(setup,tag,outer,inductive=True,mixture_mask=mask,
                                                  cell_box=box,exterior=True,axial=True,block_size=moment_options.get("block_size") or 20,seconds=seconds,
                                                  template=template,
                                                  cell_fragments=inherit,
                                                  profile_name=(f"{mask}.moment_floor.json.gz" if inherit and (ARCHIVES/f"{mask}.moment_floor.json.gz").is_file() else None),
                                                  rank_cuts=colored_rank_cuts(box) if rank_cuts else (),
                                                  split_hint=geometry_hint if rank_cuts else None)
                hint=geometry_hint or None
                if proof is not None:
                    if cell_rays:
                        remember_moment(ray_cache,i,{"moment":proof})
                    floor = colored_floor(inst,tag,outer,proof,mixture_mask=mask,cell_box=box)
                    if floor>threshold:
                        leaf = {"moment":proof}
            if leaf is None:
                edge,cut = hint or loc._split(box)
                leaf = {"split":[edge,str(cut)]}
                if mode=="colored" and not tree["rounds"] and "ordered_force_root" not in tree:
                    leaf["orbit_maximum"]=True
            nodes[key]=leaf
            persist(key)
            made+=1
            print(f"{mode} graph={mask} node={i} {next(iter(leaf))} "
                  f"lower={None if floor is None else float(floor)}",flush=True)
        row = nodes[key]
        if "split" in row:
            if "parent_support" in row:
                box=tuple(tuple(map(F,b)) for b in row["parent_support"]["box"])
                cell_order=root_order
            left,right=partition_children(mask,box,row,mode,tree["rounds"])
            orders=child_maximum_orders(mask,box,row,cell_order) if force_cells else (root_order,root_order)
            pair=((2*i+1,left,orders[0]),(2*i+2,right,orders[1]))
            pending.extend(pair if breadth else reversed(pair))
    if subtree is not None:
        print(f"{mode} graph={mask} subtree={subtree} complete",flush=True)
        return
    path.parent.mkdir(exist_ok=True)
    write_json(path,tree)
    print(f"{mode} graph={mask} complete nodes={len(nodes)}",flush=True)


def polished_tree(instance,seconds,budget,mask,*,seven=False,local_gram=False,subtree=None):
    path = ARCHIVES / "polished" / f"{mask}.json.gz"
    if path.exists():
        return mask,0
    root_archive = ARCHIVES / "root_bounds" / f"{mask}.json.gz"
    initial = read_json(root_archive)
    if initial["floor"] is None or F(initial["floor"]) > UPPER:
        return mask,0
    bounds = table_bounds()
    directory = CHECKPOINTS / "polished" / str(mask)
    directory.mkdir(parents=True,exist_ok=True)
    pending = [subtree if subtree is not None else (0,sdp.initial_box(instance,mask))]
    nodes = {}
    made = 0
    while pending:
        i,box = pending.pop()
        journal = directory / f"{i}.json.gz"
        if journal.exists():
            row = read_json(journal)
        else:
            if made == budget or stopping():
                return mask,len(pending)+1
            cuts = dict(initial["cuts"],area=True)
            if seven:
                cuts["seven_floors"]=selected_seven_floors(mask)
            row = None
            for refined in (False,True):
                model = force_root_model(instance,mask,bounds,cuts,refined,box)
                if model is None:
                    row = {"cuts":cuts,"residuals":refined,"proof":None}
                    break
                result = sdp.solve(model,seconds=seconds,ceiling=UPPER)
                if result.certificate and (result.certificate["farkas"] or result.lower>UPPER):
                    row = {"cuts":cuts,"residuals":refined,"proof":result.certificate}
                    break
                if refined and result.certificate:
                    alternate, coefficients = curve_dual(model, result.certificate)
                    if alternate > UPPER:
                        row = {"cuts": cuts, "residuals": refined, "proof": result.certificate,
                               "curve_coefficients": coefficients}
                        break
                if not refined and result.primal is not None:
                    if local_gram:
                        cuts={**cuts,"local_gram":[*cuts.get("local_gram",[]),*propose_local_gram(model,result.primal)]}
                    cuts = {**cuts,"force_squares":[*cuts.get("force_squares",[]),*propose_force_squares(model,result.primal)],"pair":cuts["pair"] + base.propose_pair_moment_rows(model,result.primal),
                            "lift":cuts["lift"] + base.propose_morse_lift_rows(model,result.primal),
                            "rank":list(cuts["rank"]) + list(sdp.spectral_cuts(model,result.primal,limit=2))}
            if row is None:
                split = branch.k_choose_split(model,result.primal) or loc._split(box)
                row = {"split":[split[0],str(split[1])]}
            made += 1
            write_json(journal,row)
        nodes[str(i)] = row
        if "split" in row:
            edge,cut = row["split"]
            left,right = branch._children(box,edge,F(cut))
            pending.extend(((2*i+2,right),(2*i+1,left)))
    if subtree is None:
        write_json(path,nodes)
    return mask,0


def parallel_polished_tree(pool,instance,mask,workers,budget,seconds,seven,local_gram):
    directory=CHECKPOINTS/"polished"/str(mask)
    while not stopping():
        if has_exclusion(mask):
            return
        pending=[(0,sdp.initial_box(instance,mask))]
        frontier=[]
        while pending:
            i,box=pending.pop()
            path=directory/f"{i}.json.gz"
            if not path.exists():
                frontier.append((i,box))
                continue
            row=read_json(path)
            if "split" in row:
                edge,cut=row["split"]
                children=loc._child_boxes(box,edge,F(cut))
                pending.extend(zip((2*i+1,2*i+2),children,strict=True))
        print(f"graph={mask} open polished leaves={len(frontier)}",flush=True)
        if not frontier:
            polished_tree(instance,seconds,0,mask)
            return
        if budget<=0:
            return
        # Distinct frontier roots own disjoint subtrees and journal files.
        batch=sorted(frontier,key=lambda job:job[0])[:min(workers,budget)]
        step=min(4,max(1,budget//len(batch)))
        jobs=[pool.submit(polished_tree,instance,seconds,step,mask,subtree=job,
                          seven=seven,local_gram=local_gram) for job in batch]
        for job in jobs:
            job.result()
        budget-=step*len(batch)


ORDERED_BOX = ARCHIVES/"ordered_candidate.json.gz"


def candidate_bound_model(setup, box, bounds, *, allow_empty=False):
    model=_candidate_base(instance_from_setup(setup),setup["candidate"],loc._coordinates(setup["witness"]),
                          tuple(map(tuple,box)),tuple(bounds.items()))
    require(allow_empty or model is not None,"contradictory ordered candidate support")
    return model


@lru_cache(maxsize=3)
def _candidate_base(inst,mask,witness,box,bound_items):
    # Only immutable inputs and the unaugmented model are shared. Preserve
    # bound iteration order and append all cell-specific rows after lookup.
    from run_morse7_rho3 import frame_rank_model, with_force_residuals
    bounds=dict(bound_items)
    root = candidate_root(inst,mask,witness)
    support = fragment_exclusion_support(inst,mask,box,root.order,rank=True,prior=LOWER,
                                         short_cut=inst.r_min,radon=True,fragment_bounds=bounds)
    if support is None:
        return None
    model = curved_exclusion_model(inst,mask,support,root.order,(),LOWER,integrated_pairs=True,
                                   fragment_bounds=bounds)
    model = with_force_residuals(model)
    model = frame_rank_model(model,witness)
    cutoff = base.ExactRow(sdp.energy_objective(model),inst.U,"sublevel_energy")
    return replace(model,psd_cones=(*model.psd_cones,area_cone(model.variables["W"])),
                   inequalities=(*model.inequalities,cutoff))


def candidate_cut_model(model,cuts):
    require(set(cuts)-{"shell_rank","force_squares","local_gram","profile","conditional_gamma","profile_tangent","fragment_costs","fragment_profiles","tetra_frames","earlier_tangents","profile_groups","profile_projection"}=={"rank","pair","lift"},
            "invalid adaptive candidate cuts")
    if "tetra_frames" in cuts:
        model=with_tetra_frames(model,cuts["tetra_frames"])
    ranks=tuple(sdp.exact_rank_row(model,cut) for cut in cuts["rank"])
    ranks+=tuple(shell_sdp_row(model,*cut) for cut in cuts.get("shell_rank",()))
    ranks+=tuple(force_square_row(model,*row) for row in cuts.get("force_squares",()))
    ranks+=tuple(local_gram_row(model,*row) for row in cuts.get("local_gram",()))
    ranks+=tuple(conditional_gamma_row(model,*row) for row in cuts.get("conditional_gamma",()))
    model=replace(model,inequalities=(*model.inequalities,*ranks))
    model=base.with_morse_lift_rows(base.with_pair_moment_rows(model,cuts["pair"]),cuts["lift"])
    if "profile" in cuts:
        name,params=cuts["profile"]
        require(isinstance(params,list),"missing inherited marginal coefficients")
        model,_=with_native_profile(model,name,params,check=True,tangent=cuts.get("profile_tangent"),
                                    extra_groups=cuts.get("profile_groups",()),schur=cuts.get("profile_projection"))
        for anchor in cuts.get("earlier_tangents",()):
            model=with_cell_tangent(model,name,params,anchor)
    else:
        require(not {"profile_tangent","earlier_tangents","profile_groups","profile_projection"}.intersection(cuts),"missing tangent source")
    if "fragment_costs" in cuts:
        require(cuts["fragment_costs"] is True,"invalid conditional fragment costs")
        model=with_fragment_costs(model,profiles=cuts.get("fragment_profiles",False))
    require("fragment_profiles" not in cuts or ((cuts["fragment_profiles"] is True or cuts["fragment_profiles"]=="quadratic_chord")
            and "fragment_costs" in cuts),
            "missing fragment profile premise")
    return model


@lru_cache(maxsize=1)
def cached_candidate_bound_model(box):
    return candidate_bound_model(read_json(SETUP),box,table_bounds())


def candidate_bound_probe(box,seconds,job):
    e,sign = job
    model = cached_candidate_bound_model(box)
    result = sdp.solve(model,objective={model.variables["s"][e]:sign},seconds=seconds)
    if result.certificate is None:
        return None
    require(not result.certificate["farkas"],"ordered candidate bound contradicts the critical point")
    value = F((result.lower*(1<<24)).__floor__(),1<<24)
    if (sign==1 and value<=box[e][0]) or (sign==-1 and -value>=box[e][1]):
        return None
    return [e,sign,str(value),result.certificate]


def candidate_bounds(pool,setup,rounds,seconds):
    root = candidate_root(instance_from_setup(setup),setup["candidate"],setup["witness"])
    history = read_json(ORDERED_BOX) if ORDERED_BOX.exists() else []
    box = tuple(tuple(map(F,b)) for b in history[-1]["box"]) if history else root.box
    for _ in range(len(history),rounds):
        orbit_path = ARCHIVES/f"{setup['candidate']}.extrema.json.gz"
        orbit_rounds = 0
        if orbit_path.exists():
            orbit_history = read_json(orbit_path)
            orbit_rounds = len(orbit_history)
            outer = tuple(tuple(map(F,b)) for b in orbit_history[-1]["box"])
            box = tuple((max(a,c),min(b,d)) for (a,b),(c,d) in zip(box,outer,strict=True))
        jobs = [(e,s) for e in range(EDGE_COUNT) for s in (1,-1)]
        if history and history[-1]["proofs"]:
            jobs = [(e,s) for e,s,_,_ in history[-1]["proofs"]]
        rows = [r for r in pool.map(partial(candidate_bound_probe,box,seconds),jobs) if r is not None]
        support=fragment_exclusion_support(root.instance,root.weak_mask,box,root.order,rank=True,prior=LOWER,
                                           short_cut=root.instance.r_min,radon=True,fragment_bounds=table_bounds())
        require(support is not None,"candidate support became empty")
        new = list(support)
        for e,sign,value,_ in rows:
            a,b = new[e]
            new[e] = (max(a,F(value)),b) if sign==1 else (a,min(b,-F(value)))
        new=base.contract_geometry(N,tuple(new),root.order)
        require(new is not None,"candidate bound eliminated its own witness")
        history.append({"proofs":rows,"orbit_rounds":orbit_rounds,"use_model_support":True,"box":[list(map(str,b)) for b in new]})
        write_json(ORDERED_BOX,history)
        print(f"ordered candidate round={len(history)} improved_duals={len(rows)} "
              f"sum_width={sum(float(b-a) for a,b in new):.6g}",flush=True)
        if new==box:
            break
        box=new


def extremal_model(instance, mask, box, edge, sign):
    from run_morse7_rho3 import with_force_residuals
    # A maximum is represented with the chosen edge first in the ordinary
    # stabilizer chain. Lower bounds use the full unordered domain. Either
    # single-edge bound then transports to every member of the orbit.
    order = (base.priority_order(N, mask, [edge, *(i for i in range(EDGE_COUNT) if i != edge)])
             if sign == -1 else ())
    support = base.exclusion_support(instance, mask, box, order, rank=True, prior=LOWER, radon=True)
    if support is None:
        return None
    model = curved_exclusion_model(instance, mask, support, (), (), LOWER, integrated_pairs=True)
    ordered = replace(model,order=order)
    order_rows = tuple(row for row in sdp._geometry_rows(ordered,True) if row.tag in ("order","order_RLT"))
    ceiling = base.ExactRow(sdp.energy_objective(model), instance.U, "sublevel_energy")
    return with_force_residuals(replace(ordered, inequalities=(*model.inequalities,*order_rows,ceiling)))


def extremal_update(box, orbit, sign, value):
    if value is None:
        return None
    bound = F((value*(1<<24)).__floor__(),1<<24)
    new = list(box)
    for e in orbit:
        lo,hi = new[e]
        new[e] = (max(lo,bound),hi) if sign == 1 else (lo,min(hi,-bound))
        if new[e][0] > new[e][1]:
            return None
    return tuple(new)


def extremal_contraction(setup, mask, rounds, seconds):
    instance = instance_from_setup(setup)
    path = ARCHIVES / f"{mask}.extrema.json.gz"
    history = read_json(path) if path.exists() else []
    box = sdp.initial_box(instance,mask)
    for previous in history:
        box = None if previous["box"] is None else tuple(tuple(map(F,v)) for v in previous["box"])
    for _ in range(len(history),rounds):
        if box is None:
            break
        new = box
        proofs = []
        for orbit in edge_orbits(mask):
            for sign in (1,-1):
                model = extremal_model(instance, mask, box, orbit[0], sign)
                receipt = None
                value = None
                if model is not None:
                    terms = {model.variables["s"][orbit[0]]: sign}
                    result = sdp.solve(model, objective=terms, seconds=seconds)
                    receipt = result.certificate
                    if receipt is None:
                        continue
                    value = None if receipt["farkas"] else result.lower
                changed = extremal_update(new,orbit,sign,value)
                if changed != new:
                    proofs.append([orbit[0],sign,receipt])
                    new = changed
                if new is None:
                    break
            if new is None:
                break
        if not proofs:
            break
        history.append({"proofs":proofs,"box":None if new is None else [list(map(str,b)) for b in new]})
        write_json(path,history)
        box = new
        print(f"mask={mask} round={len(history)} supports=" +
              str(None if box is None else [(round(float(box[o[0]][0]),5),round(float(box[o[0]][1]),5))
                                            for o in edge_orbits(mask)]),flush=True)
    return box


def fixed_edge_cells(mask,support,count):
    require(type(count) is int and 2<=count<=16,"invalid fixed-edge partition size")
    fixed=[o[0] for o in edge_orbits(mask) if len(o)==1]
    require(bool(fixed),"graph has no fixed edge")
    edge=max(fixed,key=lambda e:(bool(mask>>e&1),support[e][1]-support[e][0],-e))
    a,b=support[edge]
    limits=[a+(b-a)*i/count for i in range(count+1)]
    return tuple((*support[:edge],(lo,hi),*support[edge+1:]) for lo,hi in zip(limits,limits[1:]))


@lru_cache(maxsize=1)
def projected_engine():
    """Reuse the octamer moment algebra with a process-once rho=3 binding.

    The original module caches radial grids by interval alone. Never patch the
    imported rho=6 module or mutate engine constants after initial binding.
    """
    from importlib.util import module_from_spec, spec_from_file_location
    spec = spec_from_file_location("_morse3_projected", HERE / "run_morse8_rho6.py")
    engine = module_from_spec(spec)
    spec.loader.exec_module(engine)
    engine.RHO, engine.TAU, engine.POTENTIAL = RHO, TAU, POTENTIAL
    engine.LOWER, engine.UPPER = LOWER, UPPER
    for obj in vars(engine).values():
        if hasattr(obj, "cache_clear"):
            obj.cache_clear()
    return engine


def projected_domain(inst,mask,bounds,cell=None):
    engine = projected_engine()
    require(inst.is_stationary is True and (inst.n,inst.d,inst.potential_kind,inst.rho,inst.tau,inst.U)
            == (N,D,"morse",RHO,TAU,UPPER),"invalid stationary octamer premises")
    if cell is None:
        graph = engine.ColoredMoments(N,mask)
        box = engine.parent_moment_support(inst,mask,inst.r_min,bounds)
    else:
        raw,fixed,order,prior = cell
        graph = engine.ColoredMoments(N,mask,fixed=fixed)
        graph.order,graph.prior_budget = order,prior
        box = engine.budget_support(raw,prior)
        if box is not None:
            box = engine.colored_cell_support(inst,mask,box,fixed,inst.r_min,bounds)
        if box is not None:
            box = loc._clip_order(box,order)
    graph.fragment_bounds = bounds
    return graph,box


def projected_floor(graph,inst,box,dual,*,costs=None):
    # Use only the physical, unmixed problem. The engine first combines all
    # (gamma_e-p_e)*(2*x_f-1) terms, including PSD cross terms, under this
    # cell's stabilizer. It then bounds both signs of the shared remainder
    # and the curvature of (gamma_e-p_e)^2 on the same rational grid.
    keys = {"mask","scale","degree","box","rank","squares","marginals","virial",
            "subsets","force_projections","gamma_profile","joint_force_errors"}
    require(set(dual)-{"force_covariance","budget_multiplier"}==keys and
            ("budget_multiplier" in dual)==(graph.prior_budget is not None) and
            dual["joint_force_errors"] is True and type(dual["mask"]) is int and
            type(dual["degree"]) is int and type(dual["force_projections"]) is list and
            all(isinstance(p,(list,tuple)) and len(p)==4 and all(type(v) is int for v in p) for p in dual["force_projections"]) and
            all(type(p) is list and len(p)==4 and all(type(c) is str for c in p) for p in dual["gamma_profile"]),
            "invalid joint force receipt")
    if "force_covariance" in dual:
        pairs = census.edges(N)
        expected = [(o[0],[f for f,p in enumerate(pairs) if f!=o[0] and set(p)&set(pairs[o[0]])])
                    for o in graph.edge_orbits()]
        require([(e,neighbors) for e,neighbors,factors in dual["force_covariance"]]==expected,
                "force covariance axes differ from the cell orbits")
    return graph.colored_floor(inst,box,dual,cell_costs=costs)


def projected_box(box):
    return None if box is None else [[str(a),str(b)] for a,b in box]


def projected_moment(inst,mask,bounds,seconds,options,*,cell=None,costs=None):
    engine = projected_engine()
    graph,box = projected_domain(inst,mask,bounds,cell)
    row = {"mask":mask}
    if cell is None and box is not None and options["stationary_extents"]:
        path = CHECKPOINTS/f"stationary_extents_{mask}.json.gz"
        if path.is_file():
            axes = read_json(path)
            box = engine.stationary_extent_box(graph,inst,box,inst.r_min,bounds,axes,construction=True)
        else:
            box,axes = engine.cell_coordinate_bounds(graph,inst,box,inst.r_min,2*EDGE_COUNT,seconds,None)
            write_json(path,axes)
        row["stationary_extents"] = axes
    row["box"] = projected_box(box)
    hint = floor = None
    if box is not None:
        dual = graph.construct_colored_moment(inst,box,seconds=seconds,compact=True,localize=True,
                forces=True,covariance=options["force_covariance"],angular=options["angular"],
                sparse_sextic=options["sparse_sextic"],planes=options["planes"],
                virial_localizers=options["virial_localizers"])
        if dual is None:
            return None
        hint = dual.pop("suggested_split",None)
        floor = projected_floor(graph,inst,box,dual,costs=costs)
        row["dual"] = dual
    row["floor"] = None if floor is None else str(floor)
    return row,graph,box,floor,hint


def check_projected_moment(inst,mask,bounds,row,*,cell=None,costs=None,construction=False,audit=None):
    graph,box = projected_domain(inst,mask,bounds,cell)
    require(type(row["mask"]) is int and row["mask"]==mask,"wrong projected graph")
    if "stationary_extents" in row:
        axes = row["stationary_extents"]
        require(cell is None and box is not None and type(axes) is list and
                all(type(sign) is int for e,sign,cert in axes),"invalid stationary root extents")
        box = projected_engine().stationary_extent_box(graph,inst,box,inst.r_min,bounds,axes,
                                                      construction=construction,audit=audit)
    keys = {"mask","box","floor"} if box is None else {"mask","box","floor","dual"}
    require(set(row)-{"stationary_extents"}==keys and row["box"]==projected_box(box),
            "projected cell support differs")
    floor = None if box is None else projected_floor(graph,inst,box,row["dual"],costs=costs)
    require(row["floor"]==(None if floor is None else str(floor)),"projected moment floor differs")
    return graph,box,floor


def projected_children(graph,box,floor,costs,row):
    engine = projected_engine()
    require(box is not None and floor is not None and floor<=UPPER and row["orbit_maximum"] is True,
            "invalid projected parent")
    # Costs are nonnegative excesses per physical edge, divided by the orbit
    # size before rounding down. Their sum cannot exceed U - parent_floor.
    table = [None]*EDGE_COUNT
    for orbit in graph.edge_orbits():
        a,b,values = costs[orbit[0]]
        entry = (a,b,tuple((v*engine.BUDGET_UNIT).__floor__() for v in values))
        for e in orbit:
            table[e] = entry
    budget = UPPER-floor,tuple(table)
    # A time-limited proposal can be weaker than an ancestor. Its children
    # still lie in that ancestor's physical cell and retain its tighter slack.
    if graph.prior_budget is not None and graph.prior_budget[0]<budget[0]:
        budget = graph.prior_budget
    edge,cut = row["split"]
    children = engine.colored_children(graph.mask,box,graph.fixed,graph.order,edge,F(cut),True)
    return [(child,fixed,order,budget) for child,fixed,order in children]


def symmetric_root(setup, mask, extended=False, *, backend="clarabel", block_size=None,cells=1,
                   geometry_lifts=False,inductive=False,packing=False,mean=False,mean_power=3,refine=False,
                   exterior=False,axial=False,slack=False,seconds=75,force_projections=False,
                   force_covariance=False,angular=False,stationary_extents=False,
                   sparse_sextic=False,virial_localizers=False,planes=False):
    instance = instance_from_setup(setup)
    path = ARCHIVES / f"{mask}.symmetric.json.gz"
    if path.exists():
        return
    if force_projections or force_covariance:
        require(mask!=setup["candidate"],"projected exclusion requires a non-candidate graph")
        projected = dict(force_covariance=force_covariance,angular=angular,stationary_extents=stationary_extents,
                         sparse_sextic=sparse_sextic,virial_localizers=virial_localizers,planes=planes)
        result = projected_moment(instance,mask,table_bounds(),seconds,projected)
        if result is None:
            print(f"graph={mask} no finite projected dual",flush=True)
            return
        row,_,_,floor,_ = result
        print(f"graph={mask} exact projected floor={None if floor is None else float(floor)}",flush=True)
        if floor is not None and floor<=instance.U:
            # Existing native floors are also premises for other certificates.
            path = ARCHIVES/f"{mask}.force_floor.json.gz"
            if path.exists() and F(read_json(path)["floor"])>=floor:
                return
        write_json(path,row)
        return
    support = sdp.initial_box(instance, mask)
    contraction_path = ARCHIVES / f"{mask}.extrema.json.gz"
    history = read_json(contraction_path) if contraction_path.exists() else []
    if history:
        if history[-1]["box"] is None:
            return
        support = tuple(tuple(map(F,pair)) for pair in history[-1]["box"])
    if cells>1:
        leaves=[]
        partition=(orbit_mean_cells(mask,support,cells,mean_power) if mean else
                   ((box,None) for box in fixed_edge_cells(mask,support,cells)))
        label=f"mean_cell_p{mean_power}" if mean else "moment_cell"
        for i,(box,cell) in enumerate(partition):
            checkpoint=CHECKPOINTS/f"{label}_{mask}_{len(history)}_{cells}_{i}.json.gz"
            leaf=read_json(checkpoint) if checkpoint.exists() else None
            if leaf is None or F(leaf["floor"])<=UPPER:
                prior=leaf
                if refine and prior is None and mean and cells%2==0:
                    parent=CHECKPOINTS/f"{label}_{mask}_{len(history)}_{cells//2}_{i//2}.json.gz"
                    prior=read_json(parent) if parent.exists() else None
                parent=None
                inner_box=box
                if slack and leaf:
                    original=leaf["proof"].get("slack_parent",leaf["proof"])
                    base_floor=colored_floor(instance,mask,box,original,mean_cell=cell)
                    proposed=slack_support(instance,mask,box,original,base_floor)
                    if proposed is not None and proposed!=box:
                        parent,inner_box=original,proposed
                        print(f"graph={mask} cell={i} contracted support widths="+
                              str([round(float(proposed[o[0]][1]-proposed[o[0]][0]),5) for o in edge_orbits(mask)]),flush=True)
                previous=prior["proof"].get("inner",prior["proof"]) if refine and prior else None
                proof=construct_colored_moment(setup,mask,inner_box,extended=extended,backend=backend,
                                               block_size=block_size,inductive=inductive,mean_cell=cell,
                                               prior=previous,exterior=exterior,axial=axial)
                if proof is not None:
                    value=colored_floor(instance,mask,inner_box,proof,mean_cell=cell)
                    if leaf is None or value>F(leaf["floor"]):
                        if parent is not None:
                            proof={"slack_parent":parent,"inner":proof}
                        leaf={"floor":str(value),"proof":proof}
                        write_json(checkpoint,leaf)
            if leaf is None:
                return
            leaves.append(leaf)
            print(f"graph={mask} cell={i} exact floor={float(F(leaf['floor'])):.10f}",flush=True)
        floor=min(F(leaf["floor"]) for leaf in leaves)
        suffix="mean_cover" if mean else "moment_cover"
        path=ARCHIVES/f"{mask}.{suffix}.json.gz"
        if not path.exists() or floor>F(read_json(path)["floor"]):
            row={"extrema_rounds":len(history),"leaves":leaves,"floor":str(floor)}
            if mean:
                row["mean_power"]=mean_power
            write_json(path,row)
        return
    bound_path=ARCHIVES/f"{mask}.moment_floor.json.gz"
    if slack:
        require(bound_path.is_file(),"root slack contraction requires an archived moment bound")
        parent=read_json(bound_path)
        rounds=parent.get("extrema_rounds",0)
        require(0<=rounds<=len(history),"missing root slack premises")
        root_support=(tuple(tuple(map(F,b)) for b in history[rounds-1]["box"]) if rounds else
                      sdp.initial_box(instance,mask))
        support=slack_support(instance,mask,root_support,parent,F(parent["floor"]))
        if support is None or support==root_support:
            print(f"graph={mask} marginal slack gave no smaller support",flush=True)
            return
        print(f"graph={mask} marginal slack support="+str([(float(support[o[0]][0]),float(support[o[0]][1]))
                                                           for o in edge_orbits(mask)]),flush=True)
        row=construct_colored_moment(setup,mask,support,extended=extended,backend=backend,block_size=block_size,
                                     geometry_lifts=geometry_lifts,inductive=inductive,packing=packing,
                                     prior=parent if refine else None,exterior=exterior,axial=axial)
        if row is not None:
            floor=colored_floor(instance,mask,support,row)
            print(f"graph={mask} contracted exact floor={float(floor):.10f}",flush=True)
            path=ARCHIVES/f"{mask}.slack_floor.json.gz"
            if floor>F(parent["floor"]) and (not path.exists() or floor>F(read_json(path)["floor"])):
                write_json(path,{"extrema_rounds":rounds,"floor":str(floor),"proof":{"slack_parent":parent,"inner":row}})
        return
    row = construct_colored_moment(setup, mask, support, extended=extended,backend=backend,
                                   block_size=block_size,geometry_lifts=geometry_lifts,inductive=inductive,packing=packing,
                                   prior=read_json(bound_path) if refine and bound_path.exists() else None,exterior=exterior,axial=axial)
    if row is None:
        print(f"open invariant moment relaxation for {mask}", flush=True)
        return
    floor = colored_floor(instance, mask, support, row)
    print(f"graph={mask} exact moment floor={float(floor):.10f}", flush=True)
    row["floor"] = str(floor)
    row["extrema_rounds"] = len(history)
    if mask==setup["candidate"]:
        require(floor<=UPPER,"candidate moment floor contradicts the stationary reference")
    if exterior and bound_path.is_file():
        angular=ARCHIVES/f"{mask}.angular_floor.json.gz"
        previous=max(F(read_json(p)["floor"]) for p in (bound_path,angular) if p.is_file())
        if floor>previous:
            write_json(angular,row)
    elif floor > instance.U:
        write_json(path, row)
    elif floor > F(4,3)*LOWER[7]:
        bound_path = ARCHIVES / f"{mask}.moment_floor.json.gz"
        if not bound_path.exists() or F(read_json(bound_path)["floor"]) < floor:
            write_json(bound_path, row)


def coarse_moment_root(setup,mask,backend,block_size):
    inst=instance_from_setup(setup)
    tag=coarse_graph_tag(mask)
    outer,_=mixed_orbit_domain(inst,tag,mask)
    path=ARCHIVES/f"{mask}.coarse_moment.json.gz"
    previous=read_json(path) if path.exists() else None
    if previous and F(previous["floor"])>UPPER:
        return
    proof=construct_colored_moment(setup,tag,outer,backend=backend,block_size=block_size,
                                   inductive=True,mixture_mask=mask)
    if proof is not None:
        floor=colored_floor(inst,tag,outer,proof,mixture_mask=mask)
        print(f"physical graph={mask} coarse graph={tag} exact floor={float(floor):.10f}",flush=True)
        if floor>F(4,3)*LOWER[7] and (previous is None or floor>F(previous["floor"])):
            proof["floor"]=str(floor)
            write_json(path,proof)


def triangle_plane_cover(setup,backend,block_size,axial,exterior):
    inst=instance_from_setup(setup)
    leaves=[]
    # The five isolated vertices can be freely relabeled. Four can lie
    # on one closed side, or the five split three against two. Vanishing
    # volumes may be assigned to either side, including a collinear base.
    for case in (3,4):
        cp=CHECKPOINTS/f"triangle_plane_{case}.json.gz"
        leaf=read_json(cp) if cp.exists() else None
        tag=triangle_plane_tag(case)
        outer,_=mixed_orbit_domain(inst,tag,131)
        if leaf is None or F(leaf["floor"])<=UPPER:
            proof=construct_colored_moment(setup,tag,outer,backend=backend,block_size=block_size,
                                           inductive=True,mixture_mask=131,plane_case=case,axial=axial,exterior=exterior)
            if proof is not None:
                value=colored_floor(inst,tag,outer,proof,mixture_mask=131,plane_case=case)
                if leaf is None or value>F(leaf["floor"]):
                    leaf={"floor":str(value),"proof":proof}
                    write_json(cp,leaf)
        if leaf is None:
            return
        print(f"triangle plane case={case} exact floor={float(F(leaf['floor'])):.10f}",flush=True)
        leaves.append(leaf)
    write_json(ARCHIVES/"triangle_plane.json.gz",{"leaves":leaves,"floor":str(min(F(r["floor"]) for r in leaves))})


def histogram_cover(setup,extended,backend,requested,refine):
    inst=instance_from_setup(setup)
    rows=[]
    shared=[]
    gram_cache={}
    for count in range(EDGE_COUNT+1):
        outer,(parts,)=diameter_histogram(inst,count)
        simple=sum(n*POTENTIAL.energy_range(a,b)[0] for n,a,b in parts)
        row={"kind":"scalar","floor":str(simple)}
        diameter=ARCHIVES/"diameter"/"0.json.gz"
        if count==0 and diameter.exists() and F(read_json(diameter)["floor"])>simple:
            row={"kind":"diameter","floor":read_json(diameter)["floor"]}
        if F(row["floor"])<=UPPER:
            cp=CHECKPOINTS/f"long_pair_count_{count}.json.gz"
            saved=read_json(cp) if cp.exists() else None
            if (not requested or count in requested) and (not saved or F(saved["floor"])<=UPPER):
                proof=construct_colored_moment(setup,0,outer,extended=extended,backend=backend,histogram=count,
                                               prior=saved["proof"] if saved and refine else None,
                                               count_solver=shared if not refine and 0<count<EDGE_COUNT else None)
                if proof is not None:
                    floor=colored_floor(inst,0,outer,proof,histogram=count,gram_cache=gram_cache)
                    if floor>simple and (saved is None or floor>F(saved["floor"])):
                        saved={"kind":"moment","proof":proof,"floor":str(floor)}
                        write_json(cp,saved)
            if saved is not None and F(saved["floor"])>F(row["floor"]):
                row=saved
        rows.append(row)
        print(f"long pairs={count} {row['kind']} floor={float(F(row['floor'])):.10f}",flush=True)
    write_json(ARCHIVES/"long_pair_counts.json.gz",{"rows":rows,"floor":str(min(F(r["floor"]) for r in rows))})


def diameter_cell(setup,seconds,job,*,extended=False,backend="clarabel",block_size=None):
    i,a,b = job
    inst = instance_from_setup(setup)
    lo = sdp.initial_box(inst,0)[0][0]
    symmask = 0 if i==0 else 1
    # Relabel a longest edge to slot zero. This only distinguishes labels;
    # every actual pair remains strong and every other length is at most b.
    support = ((a,b),)+((lo,b),)*(EDGE_COUNT-1)
    path = ARCHIVES/"diameter"/f"{i}.json.gz"
    previous=F(read_json(path)["floor"]) if path.exists() else None
    if previous is not None and (previous>UPPER or not (extended or block_size or backend!="clarabel")):
        return i,str(previous)
    proof = construct_colored_moment(setup,symmask,support,maximum=bool(i),extended=extended,
                                     backend=backend,block_size=block_size)
    if proof is None:
        return i,None
    floor=colored_floor(inst,symmask,support,proof)
    if previous is not None and floor<=previous:
        return i,str(previous)
    write_json(path,{"interval":[str(a),str(b)],"proof":proof,"floor":str(floor)})
    return i,str(floor)


def diameter_intervals(instance):
    lo,hi=sdp.initial_box(instance,0)[0]
    cuts=[lo,F(9,4),F(5,2),hi]
    require(all(a<b for a,b in zip(cuts,cuts[1:])),"invalid all-strong diameter partition")
    return tuple(zip(cuts,cuts[1:]))


def weighted_fragments(mask, bounds, weights):
    # A nonnegative weighted sum of induced bounds, completed with the
    # individual lower or upper energy bounds for each remaining coefficient.
    edges = census.edges(N)
    remaining = [F(1)] * len(edges)
    choices = tuple(induced(N, mask, SIZES))
    total = F(0)
    for index, multiplier in weights:
        require(type(index) is int and 0 <= index < len(choices), "invalid fragment index")
        weight = F(multiplier)
        require(weight >= 0, "negative fragment multiplier")
        size, code, subset = choices[index]
        floor = bounds[size, code]
        require(floor is not None, "vacuous fragment in energy combination")
        total += weight * floor
        for e in subset:
            remaining[e] -= weight
    # A weak Morse pair on this compact support has negative energy since
    # the short branch is excluded. A strong pair has energy at most -tau.
    for e, weight in enumerate(remaining):
        weak = (mask >> e) & 1
        lo, hi = ((-TAU, F(0)) if weak else (F(-1), -TAU))
        total += weight * (lo if weight >= 0 else hi)
    return total


def fragment_moments(setup,masks,extended,backend,block_size,inductive,cells,power,refine,exterior=False):
    child=replace(instance_from_setup(setup),n=7,is_stationary=False)
    improvements={}
    for mask in masks:
        require((7,mask) in table_bounds(),"unknown seven-vertex fragment")
        support=sdp.initial_box(child,mask)
        parts=orbit_mean_cells(mask,support,cells,power,size=7) if cells>1 else [(support,None)]
        leaves=[]
        for i,(box,cell) in enumerate(parts):
            family="seven_angular" if exterior else "seven_mean"
            checkpoint=CHECKPOINTS/f"{family}_{mask}_{cells}_{power}_{i}.json.gz"
            old=read_json(checkpoint) if checkpoint.exists() else None
            proof=construct_colored_moment(setup,mask,box,extended=extended,backend=backend,block_size=block_size,
                                           fragment=True,inductive=inductive,mean_cell=cell,exterior=exterior,
                                           prior=old["proof"] if refine and old else None)
            if proof is not None:
                floor=colored_floor(child,mask,box,proof,mean_cell=cell)
                if old is None or floor>F(old["floor"]):
                    old={"floor":str(floor),"proof":proof}
                    write_json(checkpoint,old)
            if old is None:
                break
            print(f"seven-vertex mask={mask} cell={i} exact floor={float(F(old['floor'])):.10f}",flush=True)
            leaves.append(old)
        if len(leaves)==cells:
            floor=min(F(row["floor"]) for row in leaves)
            if floor>table_bounds()[7,mask]:
                row={"mask":mask,"floor":str(floor)}
                row.update({"mean_power":power,"leaves":leaves} if cells>1 else {"proof":leaves[0]["proof"]})
                improvements[7,mask]=row
    if exterior:
        directory=ARCHIVES/"angular_fragments"
        floors=available_seven_floors()
        for (_,mask),row in improvements.items():
            if F(row["floor"])>floors.get(mask,table_bounds()[7,mask]):
                directory.mkdir(exist_ok=True)
                write_json(directory/f"{mask}.json.gz",row)
        return
    if improvements:
        path=ARCHIVES/"seven_moment_fragments.json.gz"
        previous=read_json(path)["fragments"] if path.exists() else {}
        for (_,mask),row in improvements.items():
            if str(mask) not in previous or F(previous[str(mask)]["floor"])<F(row["floor"]):
                previous[str(mask)]=row
        bounds={**table_bounds(),**{(7,int(m)):F(row["floor"]) for m,row in previous.items()}}
        weights=combine_fragments(setup,bounds=bounds)
        write_json(path,{"fragments":previous,"weights":weights})


def combine_fragments(setup, *, bounds=None):
    from scipy.optimize import linprog, OptimizeWarning
    from warnings import catch_warnings, filterwarnings
    standalone = bounds is None
    if standalone:
        bounds=table_bounds()
    deleted = read_json(DELETIONS)
    caps = read_json(CAPS)["exclusions"] if CAPS.exists() else {}
    rows = {}
    for mask in survivor_masks(setup):
        if str(mask) in deleted or str(mask) in caps:
            continue
        choices = tuple(induced(N, mask, SIZES))
        limits = [-float(bounds[size,code]) for size, code, _ in choices]
        variable_bounds = [(-float(TAU),0) if mask >> e & 1 else (-1,-float(TAU)) for e in range(EDGE_COUNT)]
        with catch_warnings():
            filterwarnings("ignore", message="Unrecognized options detected",category=OptimizeWarning)
            result = linprog([1]*EDGE_COUNT,
                             A_ub=[[-int(e in subset) for e in range(EDGE_COUNT)] for _,_,subset in choices],
                             b_ub=limits, bounds=variable_bounds, options={"threads":1})
        if result.success:
            weights = [[i,str(F(k,1<<28))] for i,m in enumerate(result.ineqlin.marginals)
                       if (k:=max(0,round(-m*(1<<28)))) > 0]
            floor = weighted_fragments(mask, bounds, weights)
            rows[str(mask)] = {"weights":weights,"floor":str(floor)}
    if standalone:
        write_json(ARCHIVES / "weighted_fragments.json.gz", rows)
    print(f"weighted fragment floors={len(rows)} excluded={sum(F(v['floor'])>UPPER for v in rows.values())}",
          flush=True)
    return rows


def deletion_descent(instance, step=F(1,1024)):
    """One proved gradient step on each of the eight vertex deletions.

    The full gradient vanishes. After deleting i the gradient at each
    remaining vertex j is exactly the negative of the removed pair force.
    Along the step, a pair moves by at most 2*step*force_upper. A scalar
    upper pair-Hessian eigenvalue M gives Hess(E_7) <= 7*M*I since
    sum_{j<k}|h_j-h_k|^2 <= 7*sum_j |h_j|^2.
    """
    r,Dmax = instance.r_min,instance.diameter
    u = POTENTIAL._u(Interval.rational(r,Dmax))
    maxforce = max(map(abs,(-2*RHO*u*(u-1)).bounds()))
    low,high = r-2*step*maxforce,Dmax+2*step*maxforce
    require(step>0 and low>0,"descent reaches a collision")
    radial,tangent,_ = POTENTIAL.radial_hessian_intervals(Interval.rational(low**2, high**2))
    M = max(F(0),radial.bounds()[1],tangent.bounds()[1])
    gain = step - 7*M*step**2/2
    require(gain>0,"no certified descent")
    # (V')^2 = 4*rho^2*u^2*(V+1). Sum all eight deletion bounds,
    # counting each pair energy six times and each squared force twice.
    beta = gain * 4*RHO**2*POTENTIAL._u(Interval.rational(Dmax)).square().bounds()[0]/3
    require(0<beta<1,"invalid force coefficient")
    floor = base.round_down((F(4,3)*LOWER[7]+28*beta)/(1-beta))
    require(floor>F(4,3)*LOWER[7],"descent does not improve the deletion baseline")
    return {"step":str(step),"pair_force_upper":str(maxforce),"segment_min_radius":str(low),
            "pair_hessian_upper":str(M),"gain":str(gain),"beta":str(beta),"floor":str(floor)}


@lru_cache(maxsize=4096)
def candidate_journal_node(path,version):
    # The sorted journal places the node header before the (potentially
    # hundreds of MB of) proof data. Frontier scheduling needs only its edges.
    with gzip.open(path,"rt",encoding="utf-8") as stream:
        prefix=stream.read(2048)
    marker='{"node":'
    if prefix.startswith(marker):
        try:
            header,end=json.JSONDecoder().raw_decode(prefix,len(marker))
        except json.JSONDecodeError:
            pass
        else:
            if prefix[end:end+1] in (",","}"):
                return CertNode.from_json(header)
    return CertNode.from_json(read_json(path)["node"])


def candidate_frontier(root):
    directory = CHECKPOINTS/"localization"
    paths = {int(p.name.split(".")[0]):p for p in directory.glob("[0-9]*.json.gz")}
    pending = [(0,root.box)]
    open_nodes,visited = [],set()
    while pending:
        i,inherited = pending.pop()
        require(i not in visited,"duplicate candidate child")
        visited.add(i)
        if i not in paths:
            open_nodes.append((i,inherited))
            continue
        node = candidate_journal_node(paths[i],paths[i].stat().st_mtime_ns)
        require(node.node_id==i,"candidate journal ID differs")
        if node.kind=="split":
            box = loc._clip_order(inherited,root.order)
            require(box is not None and node.children[1]>node.children[0]>i,"invalid candidate journal split")
            children=loc._child_boxes(box,node.split_edge,node.split_value)
            pending.extend(zip(node.children,children,strict=True))
    require(paths.keys()<=visited,"unreachable candidate journal record")
    return sorted(open_nodes),max(visited)+1


@lru_cache(maxsize=1024)
def candidate_pair_quadratics(lo,hi):
    """Propose quadratic minorants of V using the sampled lifted univariate curve."""
    import numpy as np
    from scipy.spatial import ConvexHull,QhullError
    q=np.linspace(float(lo),float(hi),13)
    u=np.exp(float(RHO)*(1-np.sqrt(q)))
    data=np.column_stack((q,q*q,u*(u-2)))
    try:
        planes=ConvexHull(data).equations
    except QhullError:
        return ()
    rows=set()
    for a,b,c,_ in planes:
        if c>=-1.e-8:
            continue
        l,h=(F(round(float(-x/c)*4096),4096) for x in (a,b))
        floor=base.pair_moment_floor(POTENTIAL,lo,hi,l,h)
        rows.add((str(F((floor*2**32).__floor__(),2**32)),str(l),str(h),str(lo),str(hi)))
    return tuple(sorted(rows))


def candidate_energy_leaf(setup,seconds,job,refine=False,inherit=False,*,radial_probe=False,screen=False):
    i,inherited=job
    root,ref,_,_=candidate_reference()
    box=loc._clip_order(inherited,root.order)
    if box is None:
        return {"node":CertNode(i,"order_infeasible",certificate=str(i)).to_json(),
                "receipt":{"closure":"order_infeasible","representative":None}}
    if all(a<=q<=b for q,(a,b) in zip(ref.distances,box,strict=True)):
        return localize(setup,seconds,0,True,job=job)
    rounds=0
    if ORDERED_BOX.exists():
        history=ordered_supports(ORDERED_BOX,ORDERED_BOX.stat().st_mtime_ns)
        rounds=len(history)
        if rounds:
            clipped=tuple((max(a,c),min(b,d)) for (a,b),(c,d) in zip(box,history[-1],strict=True))
            box=loc._clip_order(clipped,root.order) if all(a<=b for a,b in clipped) else None
    proof=None
    value=None
    if box is not None:
        floors=selected_seven_floors(root.weak_mask)
        model=candidate_bound_model(setup,box,with_seven_floors(table_bounds(),floors),allow_empty=True)
        cuts={"pair":[],"rank":[],"lift":[]}
        raw=None
        if refine and model is not None:
            rank_proof,estimate=propose_shell_rank(model.box)
            if estimate>float(UPPER):
                bound=shell_rank_floor(model.box,rank_proof)
                if bound>UPPER:
                    value,raw=bound,{"shell_rank_floor":rank_proof}
        if model is not None and raw is None:
            cuts["pair"]=[[e,*r] for e,(a,b) in enumerate(colored_support(model.box))
                          for r in candidate_pair_quadratics(a,b)]
            base_model=model
            model=candidate_cut_model(base_model,cuts)
            if inherit:
                name=f"{root.weak_mask}.moment_floor.json.gz"
                model,params=with_native_profile(model,name)
                cuts["profile"]=[name,params]
            result=sdp.solve(model,seconds=seconds,ceiling=UPPER)
            for iteration in range(3 if inherit else 1):
                if (not refine or result.primal is None or not result.certificate or result.certificate["farkas"]
                        or result.lower>UPPER or (not inherit and result.lower<=UPPER-F(1,2))
                        or (iteration and result.lower<=UPPER-F(1,5))):
                    break
                extra={"pair":base.propose_pair_moment_rows(model,result.primal),
                       "rank":list(sdp.spectral_cuts(model,result.primal,limit=4)),
                       "lift":base.propose_morse_lift_rows(model,result.primal),
                       "shell_rank":shell_sdp_cuts(model,result.primal)}
                if inherit:
                    extra.update(force_squares=propose_force_squares(model,result.primal),
                                 local_gram=propose_local_gram(model,result.primal),
                                 conditional_gamma=propose_conditional_gamma(model,result.primal))
                for kind,rows in extra.items():
                    existing=cuts.get(kind,[])
                    extra[kind]=existing+[row for row in rows if row not in existing]
                if inherit:
                    extra["profile"]=cuts["profile"]
                if extra==cuts:
                    break
                stronger=candidate_cut_model(base_model,extra)
                trial=sdp.solve(stronger,seconds=seconds,ceiling=UPPER)
                if trial.certificate and (trial.certificate["farkas"] or trial.lower>result.lower):
                    model,cuts,result=stronger,extra,trial
                else:
                    break
            raw=result.certificate
            if raw is None or not raw["farkas"]:
                value=result.lower if raw is not None else None
                if raw is not None and value<=UPPER:
                    alternate,coeff=curve_dual(model,raw)
                    value=max(value,alternate)
                    if alternate>UPPER:
                        value,raw=alternate,{"proof":raw,"curve_coefficients":coeff}
                    elif inherit:
                        slacks=[]
                        support=curve_support(model,raw,coeff,slack_rows=slacks)
                        if support is not None:
                            child=candidate_bound_model(setup,support,with_seven_floors(table_bounds(),floors),
                                                        allow_empty=True)
                            trial=None
                            child_proof=None
                            child_bound=None
                            if child is not None:
                                child=with_dual_slack(candidate_cut_model(child,cuts),slacks)
                                trial=sdp.solve(child,seconds=seconds,ceiling=UPPER)
                                child_proof=trial.certificate
                                if child_proof and not child_proof["farkas"]:
                                    child_bound=trial.lower
                                    if child_bound<=UPPER:
                                        curve,child_coeff=curve_dual(child,child_proof)
                                        if curve>child_bound:
                                            child_bound=curve
                                            child_proof={"dual":child_proof,"curve_coefficients":child_coeff}
                                    value=max(value,child_bound)
                            if child is None or (child_proof and (child_bound is None or child_bound>UPPER)):
                                raw={"proof":raw,"curve_coefficients":coeff,"pooled":True,
                                     "child":child_proof}
                                value=child_bound
                if (value is None and not (raw and "child" in raw)) or (value is not None and value<=UPPER):
                    if inherit and value is not None and (radial_probe or UPPER-value<F(1,10)):
                        ball=read_json(RADIAL_BALL)
                        nearest=sum(max(a-q,q-b,F(0))**2 for (a,b),q in zip(model.box,ref.distances,strict=True))
                        if nearest<=F(ball["limit"]):
                            exterior=radial_exterior_model(model,ref.distances,ball)
                            trial=sdp.solve(exterior,seconds=seconds,ceiling=UPPER,
                                            certify_above=UPPER if screen else None)
                            if trial.certificate:
                                receipt={"dual":trial.certificate}
                                bound=trial.lower
                                if not trial.certificate["farkas"] and bound<=UPPER:
                                    bound,coeff=curve_dual(exterior,trial.certificate)
                                    receipt["curve_coefficients"]=coeff
                                if trial.certificate["farkas"] or bound>UPPER:
                                    inner={"radial_exterior":receipt,"cuts":cuts,"seven_floors":floors}
                                    proof={"ordered_rounds":rounds,"inner":inner} if rounds else inner
                                    return {"node":CertNode(i,"localized",certificate=str(i)).to_json(),
                                            "receipt":{"closure":"rigidity_ball","representative":0,"objective":"distance",
                                                       "proof":proof,"lower":str(-evaluate_secant(ball))}}
                    edge,cut=branch.k_choose_split(model,result.primal) or loc._split(box)
                    return {"split":[edge,str(cut)],"trial_floor":None if value is None else str(value)}
        proof={"fragment_energy":raw,"seven_floors":floors,"cuts":cuts}
    if rounds:
        proof={"ordered_rounds":rounds,"inner":proof}
    closure="excluded_farkas" if value is None else "excluded_energy"
    return {"node":CertNode(i,"farkas" if value is None else "dual",certificate=str(i)).to_json(),
            "receipt":{"closure":closure,"representative":0,"objective":"energy","proof":proof,
                       "lower":None if value is None else str(value)}}


@lru_cache(maxsize=4096)
def curve_cost_grid(lo, hi, coefficients):
    """Keep all 128 rational chord bounds on one exact denominator."""
    parts = [lift_chord_numerators(POTENTIAL, lo+(hi-lo)*j/4, lo+(hi-lo)*(j+1)/4, coefficients)
             for j in range(4)]
    denominator = lcm(*(den for _, den in parts))
    values = tuple(v*(denominator//den) for numbers, den in parts for v in numbers)
    return values, denominator


@lru_cache(maxsize=1024)
def curve_cost_cells(lo, hi, coefficients):
    values, denominator = curve_cost_grid(lo, hi, coefficients)
    step = (hi-lo)/len(values)
    return tuple((lo+i*step, lo+(i+1)*step, F(v, denominator)) for i, v in enumerate(values))


def inherit_curve_cells(cell, budgets, order):
    for parent, (coefficients, minima, slack), _ in budgets:
        grids = []
        cost = F(0)
        for (lo,hi), (a,b), raw, minimum in zip(cell, parent, coefficients, minima, strict=True):
            if hi < a or b < lo:
                return None
            values, denominator = curve_cost_grid(a, b, tuple(map(F,raw)))
            n = len(values)
            step = (b-a)/n
            # At a shared endpoint both closed bins intersect the input interval.
            first = max(0, ((lo-a)/step).__ceil__()-1) if step else 0
            last = min(n-1, ((hi-a)/step).__floor__()) if step else n-1
            cheapest = min(values[first:last+1])
            cost += F(cheapest, denominator)-minimum
            grids.append((lo, hi, a, step, values, denominator, first, last, cheapest))
        remaining = slack-cost
        if remaining < 0:
            return None
        narrowed = []
        for lo, hi, a, step, values, denominator, first, last, cheapest in grids:
            limit = cheapest+(remaining*denominator).__floor__()
            while values[first] > limit:
                first += 1
            while values[last] > limit:
                last -= 1
            narrowed.append((max(lo,a+first*step), min(hi,a+(last+1)*step)))
        cell = loc._clip_order(tuple(narrowed),order)
        if cell is None:
            return None
    return cell


def joint_curve_cells(cell,budgets,order):
    """Minimize positive combinations of ancestral costs on the same labeled radial bins."""
    if len(budgets)<2:
        return cell
    bins=32
    unit=1<<32
    grids=[[a+(b-a)*F(j,bins) for j in range(bins+1)] for a,b in cell]
    profiles=[]
    # Retain the root and at most the three nearest bounds, without duplicating them.
    for index in sorted({0,*range(max(0,len(budgets)-3),len(budgets))}):
        parent,(coeffs,minima,slack),_=budgets[index]
        rows=[]
        for grid,(a,b),c,m in zip(grids,parent,coeffs,minima,strict=True):
            source=curve_cost_cells(a,b,tuple(map(F,c)))
            edges=[]
            for l,h in zip(grid,grid[1:]):
                if a==b:
                    first,last=0,len(source)-1
                else:
                    first=max(0,((l-a)*len(source)/(b-a)).__ceil__()-1)
                    last=min(len(source)-1,((h-a)*len(source)/(b-a)).__floor__())
                if first>last:
                    return None
                edges.append(((min(v for _,_,v in source[first:last+1])-m)*unit).__floor__())
            rows.append(edges)
        profiles.append((rows,(slack*unit).__floor__()))
    allowed=[[True]*bins for _ in cell]
    for (a,u),(b,v) in combinations(profiles,2):
        for x,y in ((1,1),(1,4),(4,1)):
            costs=[[x*i+y*j for i,j in zip(l,r,strict=True)] for l,r in zip(a,b,strict=True)]
            minima=[min(p for p,ok in zip(row,keep,strict=True) if ok) for row,keep in zip(costs,allowed,strict=True)]
            spare=x*u+y*v-sum(minima)
            if spare<0:
                return None
            for m,row,keep in zip(minima,costs,allowed,strict=True):
                for i,c in enumerate(row):
                    if c>m+spare:
                        keep[i]=False
    result=tuple((grid[keep.index(True)],grid[bins-keep[::-1].index(True)]) for grid,keep in zip(grids,allowed,strict=True))
    return loc._clip_order(result,order)


def parent_geometric_rows(model,dual,slack):
    """Keep the geometric part of the very same Lagrangian that proved the curve budget."""
    coeffs,minima,budget=slack
    cols=[base.morse_lift_columns(model,e) for e in range(EDGE_COUNT)]
    selected=[(w,model.inequalities[i]) for i,w in coupled_curve_weights(model,dual,cols)
              if model.inequalities[i].tag in ("conditional_force_curve","force_square","shell_rank_distance",
                                               "native_geometric_budget","native_marginal_budget","localized_distance_gram")]
    selected=sorted(selected,key=lambda item:-item[0])[:24]
    weighted=[(F(w,sdp.UNIT),r) for w,r in selected]
    weighted.extend((F(1),r) for r in sdp.exact_psd_rows(model,dual["factors"]))
    # On the sublevel, sum(g_e) + sum weight*(rhs-row*x) <= sum(min_e)+budget.
    terms={j:F(v) for group,raw in zip(cols,coeffs,strict=True) for j,v in zip(group,raw,strict=True)}
    rhs=sum(minima)+budget
    for weight,row in weighted:
        rhs-=weight*row.rhs
        for j,v in row.terms.items():
            terms[j]=terms.get(j,0)-weight*v
    return tuple(r for _,r in selected)+(base.ExactRow(terms,rhs,"parent_geometric_budget"),)


def contract_lifted_budget(box,variables,row,order,*,packed=False):
    """Separate q*q and gamma*q in an inherited geometric inequality on this box."""
    m=len(box)
    gamma=tuple(POTENTIAL.gamma_interval(Interval.rational(a,b)).bounds() for a,b in box)
    pivots=[min(max(F(1),a),b) for a,b in box]
    g_pivots=[POTENTIAL.gamma_interval(Interval.rational(q)).midpoint().bounds()[0] for q in pivots]
    coeffs=[[F(0)]*6 for _ in box]
    rhs=row.rhs
    terms=row.terms
    for j,name in ((0,"s"),(2,"u"),(3,"w"),(4,"gamma"),(5,"tau")):
        for e,col in enumerate(variables[name]):
            coeffs[e][j]=terms.get(col,F(0))
    def product_minorant(c,x,y,x0,y0):
        # McCormick corner tangents; the pivot only selects between valid planes.
        corners=((x[0],y[0]),(x[1],y[1])) if c>0 else ((x[0],y[1]),(x[1],y[0]))
        a,b=max(corners,key=lambda xy:c*(xy[0]*y0+xy[1]*x0-xy[0]*xy[1]))
        return c*b,c*a,c*a*b
    for (e,f),k in sdp._lift_indices(m).items():
        c=terms.get(variables["W"][k],0)
        if not c:
            continue
        if e==f:
            coeffs[e][1]+=c
        else:
            u,v,shift=product_minorant(c,box[e],box[f],pivots[e],pivots[f])
            coeffs[e][0]+=u
            coeffs[f][0]+=v
            rhs+=shift
    for col,(e,f) in zip(variables["force_product"],((e,f) for e in range(m) for f in range(m) if e!=f),strict=True):
        c=terms.get(col,0)
        if c:
            u,v,shift=product_minorant(c,gamma[e],box[f],g_pivots[e],pivots[f])
            coeffs[e][4]+=u
            coeffs[f][0]+=v
            rhs+=shift
    require(set(terms)<=set().union(*variables.values()) and set(variables)=={"s","W","u","w","tau","gamma","force_product"},
            "unrecognized geometric budget coordinates")
    bins=[]
    for (a,b),raw in zip(box,coeffs,strict=True):
        # Widen before evaluation so neighboring subcells reuse dyadic grids.
        l,h=F((4096*a).__floor__(),4096),F((4096*b).__ceil__(),4096)
        ns,d=lift_chord_numerators(POTENTIAL,l,h,tuple(raw))
        step=(h-l)/len(ns)
        bins.append([(max(a,l+k*step),min(b,l+(k+1)*step),F(v,d))
                     for k,v in enumerate(ns) if l+k*step<=b and a<=l+(k+1)*step])
    minima=[min(v for _,_,v in bins_e) for bins_e in bins]
    spare=rhs-sum(minima)
    if spare<0:
        return None
    if packed and any(radial_conflict(box,bins,rhs,k) for k in range(1,5)):
        return None
    narrowed=[]
    for options,floor in zip(bins,minima,strict=True):
        kept=[(a,b) for a,b,v in options if v<=floor+spare]
        narrowed.append((kept[0][0],kept[-1][1]))
    return loc._clip_order(tuple(narrowed),order)


def candidate_interval_energy(cell):
    require(len(cell)==EDGE_COUNT,"incomplete candidate distance box")
    return sum((POTENTIAL.energy_interval(Interval.rational(a,b)) for a,b in cell),loc.ZERO).bounds()


def candidate_split(model,support,primal,hint,sensitivity):
    if sensitivity:
        def score(e):
            a,b=support[e]
            gamma=POTENTIAL.gamma_interval(Interval.rational(a,b))
            return (b-a)*(gamma.hi-gamma.lo)
        for e in sorted(range(len(support)),key=score,reverse=True):
            a,b=support[e]
            cut=branch._dyadic_between(a,b,(a+b)/2)
            if cut is not None:
                return e,cut
    return hint or branch.k_choose_split(replace(model,box=support),primal) or loc._split(support)


def candidate_sublevel_partition(setup, box, floors, rows, *, seconds=None, budget=0, save=None, audit=None, prefix=None,
                                refinement_rounds=1,geometric_projection=False,physical=None,
                                initial_dual=False,sextic=None,moment_check=None,deadline=None,root_value=None,proposal=False,
                                shell_case=None,interval_floor=False,radial_probe=False,sensitivity_split=False,
                                screen=False,build_ids=None,moment_options=None,cell_rays=False):
    """Carry the parent energy dual's scalar supports and pooled slack through a split."""
    building = seconds is not None
    require(not proposal or root_value is not None,"proposal mode requires a root-floor query")
    if root_value is not None:
        require(not building and physical is not None and not root_value and set(rows)=={"0"} and
                "dual" in rows["0"] and "split" not in rows["0"],"invalid physical root-floor query")
    validating=not building and not proposal
    require(building or build_ids is None,"cannot restrict exact partition replay")
    deferred=False
    ray_cache={}
    bounds = with_seven_floors(table_bounds(), floors)
    is_candidate=physical is None
    if is_candidate:
        root=candidate_reference()[0]
    else:
        instance=instance_from_setup(setup)
        require(physical!=setup["candidate"],"candidate topology in physical exclusion")
        if shell_case is None:
            order=sdp.order_chain(N,physical)
        else:
            shell,inherited_order=shell_case
            require(physical in (0,shell) and not initial_dual,"incompatible fixed shell partition")
            order=shell_cell_order(shell,box,inherited_order)
            if audit is not None:
                corner_audit=audit
                audit=lambda model:corner_audit(replace(model,order=order))
        root=BoxModelSpec(instance,physical,box,{},order=order)
    ancestors=()
    variables=None
    if initial_dual:
        require(not is_candidate,"unexpected physical root budget")
        parent,_,slack,geometry=ordered_force_data(root.instance,physical,validating)
        ancestors=((parent.box,slack,geometry),)
        variables=parent.variables
    pending=[(0,box,ancestors)]
    seen = set()
    made = 0
    complete=set()
    geometry_needed=building or any("parent_geometry" in row or "geometric_projection" in row for row in rows.values())
    if building:
        split_ids=(rows.split_ids if isinstance(rows,CandidateCellRows) else
                   {int(k) for k,row in rows.items() if "split" in row})
        for index in sorted(map(int,rows),reverse=True):
            if index not in split_ids or (2*index+1 in complete and 2*index+2 in complete):
                complete.add(index)
    while pending:
        i, cell, ancestors = pending.pop()
        key = str(i)
        prepared=None
        fresh_value=None
        if building and i in complete:
            # Only construction skips recorded subtrees. Exact replay visits
            # every node with its inherited support and dual budget.
            recorded=[i]
            while recorded:
                j=recorded.pop()
                seen.add(str(j))
                if j in split_ids:
                    recorded.extend((2*j+1,2*j+2))
            continue
        if build_ids is not None and key not in rows and i not in build_ids:
            deferred=True
            continue
        if prefix is not None and key not in rows:
            prefix.append(i)
            continue
        seen.add(key)
        if validating and prefix is None and len(rows)>128 and len(seen)%128==0:
            print(f"exact partition replay visited {len(seen)}/{len(rows)} subcells",flush=True)
        if key not in rows and (not building or made >= budget or stopping() or (deadline is not None and monotonic()>=deadline)):
            require(building, "missing inherited candidate subcell")
            return False
        cell = loc._clip_order(cell, root.order)
        cover_kind=None
        if key in rows:
            cover_kind=rows[key].get("graph_cover")
        elif geometric_projection and physical:
            cover_kind=graph_cover_kind(physical)
        if cover_kind is not None:
            require(not is_candidate and physical!=0,"unrelated covered graph")
            if cell is not None:
                cell=graph_cover_support(root.instance,physical,cell,cover_kind,validating)
                if cell is not None:
                    cell=loc._clip_order(cell,root.order)
        contract = bool(ancestors) if key not in rows else rows[key].get("parent_bins",False)
        require(type(contract) is bool,"invalid inherited bin contraction")
        if contract and cell is not None:
            cell = inherit_curve_cells(cell,ancestors,root.order)
        joint=(geometric_projection and len(ancestors)>=2 if key not in rows else rows[key].get("joint_bins",False))
        require(type(joint) is bool and (not joint or len(ancestors)>=2),"joint bands lack two ancestors")
        if joint and cell is not None:
            cell=joint_curve_cells(cell,ancestors,root.order)
        project=(bool(ancestors) and geometric_projection if key not in rows else rows[key].get("geometric_projection",False))
        require(type(project) is bool and (not project or (ancestors and variables is not None)),
                "geometric projection lacks its parent budget")
        if project and cell is not None:
            geometric=ancestors[-1][2][-1]
            require(geometric.tag=="parent_geometric_budget","missing geometric minorant")
            cell=contract_lifted_budget(cell,variables,geometric,root.order)
        face=(geometric_projection if key not in rows else rows[key].get("face_support",False))
        require(type(face) is bool,"invalid candidate face contraction")
        normal=face if key not in rows else rows[key].get("normal_forces",False)
        require(type(normal) is bool and (not normal or face),"normal forces lack a face domain")
        if face and cell is not None:
            cell=face_support(root.instance,root.weak_mask,cell,root.order,normal_forces=normal)
        carry=bool(ancestors) if key not in rows else rows[key].get("parent_geometry",False)
        require(type(carry) is bool,"invalid parent geometry selector")
        link=bool(ancestors) if key not in rows else rows[key].get("linked_energy",False)
        require(type(link) is bool and (not link or ancestors),"missing parent energy bound")
        bands=link if key not in rows else rows[key].get("cell_energy_bands",False)
        require(type(bands) is bool and (not bands or link),"cell energy bands lack the parent energy bound")
        domains=tuple(parent for parent,_,_ in ancestors) if bands else ()
        slacks=tuple(slack for _,slack,_ in ancestors)
        extra_rows=tuple(r for _,_,group in ancestors for r in group) if carry else ()
        flags={k:True for k,enabled in (("parent_bins",contract),("geometric_projection",project),
                                       ("face_support",face),("normal_forces",normal),("joint_bins",joint),("linked_energy",link),("cell_energy_bands",bands)) if enabled}
        if cover_kind is not None:
            flags["graph_cover"]=cover_kind
        if key in rows and "interval_floor" in rows[key]:
            require(is_candidate and cell is not None,"unrelated candidate interval bound")
            lower,_=candidate_interval_energy(cell)
            require(lower>UPPER and rows[key]==dict(flags,interval_floor=str(lower)),
                    "invalid candidate interval terminal")
            continue
        if is_candidate and cell is not None and key not in rows and interval_floor:
            lower,_=candidate_interval_energy(cell)
            if lower>UPPER:
                rows[key]=dict(flags,interval_floor=str(lower))
                made+=1
                save(key,rows[key])
                print(f"candidate subcell={i} interval_floor={float(lower)}",flush=True)
                continue
        if is_candidate and cell is not None and ((key not in rows and (geometric_projection or radial_probe)) or
                                 (key in rows and "radial_membership" in rows[key])):
            ref=candidate_reference()[1].distances
            limit=F(read_json(RADIAL_BALL)["limit"])
            distance=loc._box_distance_upper(cell,ref)
            mode="box" if distance<=limit else None
            if mode is None and distance<=8*limit and (key in rows or geometric_projection):
                tightened=force_newton_box(cell,read_json(NEWTON))
                if tightened is None or loc._box_distance_upper(tightened,ref)<=limit:
                    mode="newton"
            if key in rows:
                require(mode is not None and rows[key]==dict(flags,radial_membership=mode),
                        "candidate cell does not enter the certified radial region")
                continue
            if mode is not None:
                rows[key]=dict(flags,radial_membership=mode)
                made+=1
                save(key,rows[key])
                print(f"candidate subcell={i} radial_membership={mode}",flush=True)
                continue
        if cell is not None and key in rows and "radial_obstruction" in rows[key]:
            h=rows[key]["radial_obstruction"]
            require(ancestors and rows[key]==dict(flags,radial_obstruction=h) and inherited_conflict(cell,ancestors[-1],h),
                    "unverified five-point radial contradiction")
            continue
        if cell is not None and key not in rows and geometric_projection and ancestors:
            obstruction=next((h for h in range(1,5) if inherited_conflict(cell,ancestors[-1],h)),None)
            if obstruction is not None:
                rows[key]=dict(flags,radial_obstruction=obstruction)
                made+=1
                save(key,rows[key])
                print(f"candidate subcell={i} five_point_hits={obstruction}",flush=True)
                continue
        if cell is None:
            base_model=None
        elif is_candidate:
            base_model=candidate_bound_model(setup,cell,bounds,allow_empty=True)
        else:
            if shell_case is None:
                base_model=force_root_model(root.instance,physical,bounds,{"rank":[],"pair":[],"lift":[],"area":True},True,cell)
            else:
                base_model=shell_force_model(root.instance,shell,cell,physical,fixed_order=root.order)
            if base_model is not None:
                cutoff=base.ExactRow(sdp.energy_objective(base_model),root.instance.U,"sublevel_energy")
                base_model=replace(base_model,inequalities=(*base_model.inequalities,cutoff))
        if base_model is not None:
            variables=base_model.variables
        if base_model is not None and extra_rows:
            base_model=replace(base_model,inequalities=(*base_model.inequalities,*extra_rows))
        if base_model is None:
            empty=dict(flags,empty=True)
            if building and key not in rows:
                rows[key] = empty
                made += 1
                save(key,rows[key])
            require(rows[key] == empty, "unexpected receipt in empty candidate subcell")
            continue
        if key in rows and "force_premise" in rows[key]:
            terminal=rows[key]
            premise_flags=set(flags)|({"parent_geometry"} if carry else set())
            require(moment_check is not None and
                    set(terminal)-premise_flags in ({"force_premise"},{"force_premise","sparse_leaf"}),
                    "unattached physical moment premise")
            premise=terminal["force_premise"]
            model=with_dual_slack(candidate_cut_model(base_model,premise["cuts"]),slacks,check=True,link_energy=link,energy_domains=domains)
            if audit is not None:
                audit(model)
            sub,external=force_moment_domain(model,premise,True)
            if sub is None:
                require("sparse_leaf" not in terminal,"moment attached to an empty sublevel")
            else:
                floor=moment_check(root.instance,root.weak_mask,sub,terminal["sparse_leaf"],external)
                require(floor is None or floor>UPPER,"inconclusive physical sextic leaf")
            continue
        if key not in rows:
            cuts = {"rank":[], "lift":[], "pair":[[e,*r] for e,(a,b) in enumerate(colored_support(base_model.box))
                                                   for r in candidate_pair_quadratics(a,b)]}
            frames=propose_tetra_frames(base_model.box)
            if is_candidate and geometric_projection:
                frames.extend(candidate_axis_frames(base_model.box))
            if frames:
                cuts["tetra_frames"]=frames
            if refinement_rounds>1 or not is_candidate:
                cuts.update(fragment_costs=True,fragment_profiles="quadratic_chord")
            histogram_profile=shell_case is not None and physical==0
            name=f"shell_histogram_{shell}" if histogram_profile else f"{root.weak_mask}.moment_floor.json.gz"
            if cover_kind=="fixed":
                name=select_fixed_profile(root.instance,physical,base_model.box,name)
            source=ARCHIVES/name
            have_profile=is_candidate or histogram_profile or "#" in name or source.is_file()
            if have_profile:
                _,params=with_native_profile(base_model,name)
                cuts["profile"]=[name,params]
                cuts["profile_groups"]=[[]]
                if geometric_projection and source.is_file() and profile_degree(source,source.stat().st_mtime_ns)==4:
                    cuts["profile_projection"]=[profile_pivots(root.weak_mask,source,source.stat().st_mtime_ns),None]
            projected=candidate_cut_model(base_model,cuts)
            model = with_dual_slack(projected,slacks,link_energy=link,energy_domains=domains)
            result = sdp.solve(model,seconds=seconds,ceiling=UPPER)
            best=cuts,model,result
            closing_curve=None
            for iteration in range(refinement_rounds):
                if result.primal is None or not result.certificate or result.certificate["farkas"] or result.lower>UPPER:
                    break
                if refinement_rounds>1 and result.lower>UPPER-F(1,4):
                    value,coefficients=curve_dual(model,result.certificate)
                    if value>UPPER:
                        best=cuts,model,result
                        closing_curve=value,coefficients
                        break
                extra=dict(cuts)
                proposals={"shell_rank":shell_sdp_cuts(model,result.primal),
                           "conditional_gamma":propose_conditional_gamma(model,result.primal),
                           "rank":sdp.spectral_cuts(model,result.primal,limit=4),
                           "lift":base.propose_morse_lift_rows(model,result.primal)}
                if iteration:
                    proposals["local_gram"]=propose_local_gram(model,result.primal)
                    proposals["force_squares"]=propose_force_squares(model,result.primal)
                    extra["fragment_costs"]=True
                for family,new in proposals.items():
                    previous=cuts.get(family,[])
                    extra[family]=[*previous,*(row for row in new if row not in previous)]
                if "profile_tangent" in cuts:
                    extra["earlier_tangents"]=[*cuts.get("earlier_tangents",[]),cuts["profile_tangent"]]
                if "profile" in cuts:
                    anchor=profile_tangent_anchor(base_model,name,result.primal)
                    if "profile_projection" in cuts:
                        extra["profile_projection"]=[cuts["profile_projection"][0],anchor]
                    elif source.is_file() and profile_degree(source,source.stat().st_mtime_ns)==4:
                        extra["profile_tangent"]=anchor
                    selected=[]
                    with_native_profile(base_model,name,params,separate=(result.primal,selected))
                    if selected not in cuts["profile_groups"]:
                        extra["profile_groups"]=[*cuts["profile_groups"],selected]
                stronger = with_dual_slack(candidate_cut_model(base_model,extra),slacks,link_energy=link,energy_domains=domains)
                trial = sdp.solve(stronger,seconds=seconds,ceiling=UPPER)
                if not trial.certificate:
                    break
                cuts,model,result=extra,stronger,trial
                if trial.certificate["farkas"] or trial.lower>best[2].lower:
                    best=cuts,model,result
            cuts,model,result=best
            dual = result.certificate
            if dual is None:
                return False
            row = {"cuts":cuts,"dual":dual}
            fresh_value=result.lower
            if not dual["farkas"] and result.lower<=UPPER:
                lower,coeff = closing_curve or curve_dual(model,dual)
                fresh_value=lower
                row["curve_coefficients"] = coeff
                if lower<=UPPER:
                    slack,hint=[],[]
                    support=curve_support_from_bound(model,lower,coeff,slack_rows=slack,gap_hint=hint)
                    require(support is not None and len(slack)==1,"unexplained empty marginal support")
                    prepared=model,dual,support,slack[0]
                    edge,cut=candidate_split(model,support,result.primal,hint,is_candidate and sensitivity_split)
                    row["split"] = [edge,str(cut)]
            if is_candidate and "split" in row and (radial_probe or lower>UPPER-F(1,4)):
                ball=read_json(RADIAL_BALL)
                ref=candidate_reference()[1].distances
                nearest=sum(max(a-q,q-b,F(0))**2 for (a,b),q in zip(model.box,ref,strict=True))
                if nearest<=F(ball["limit"]):
                    outer=radial_exterior_model(model,ref,ball)
                    # Previously gated probes may be closure-only. Never screen
                    # a dual that will supply the descendants' support or slack.
                    close_only=screen and lower<=UPPER-F(1,4)
                    trial=sdp.solve(outer,seconds=seconds,ceiling=UPPER,
                                    certify_above=UPPER if close_only else None)
                    if trial.certificate:
                        receipt={"cuts":cuts,"dual":trial.certificate,"exterior":True}
                        bound=trial.lower
                        if not trial.certificate["farkas"] and bound<=UPPER:
                            bound,receipt["curve_coefficients"]=curve_dual(outer,trial.certificate)
                        if not close_only and not trial.certificate["farkas"] and lower<bound<=UPPER:
                            slack,hint=[],[]
                            support=curve_support_from_bound(outer,bound,receipt["curve_coefficients"],slack_rows=slack,gap_hint=hint)
                            require(support is not None and len(slack)==1,"missing radial exterior support")
                            prepared=outer,trial.certificate,support,slack[0]
                            edge,cut=candidate_split(outer,support,trial.primal,hint,sensitivity_split)
                            receipt["split"]=[edge,str(cut)]
                        if trial.certificate["farkas"] or bound>UPPER or "split" in receipt:
                            row,model,result=receipt,outer,trial
                            fresh_value=bound
            if "split" in row and "exterior" not in row and sextic is not None:
                cover,paired,sparse_seconds=sextic
                premise={k:v for k,v in row.items() if k!="split"}
                sub,external=force_moment_domain(model,premise,False)
                terminal=dict(flags,force_premise=premise)
                if carry:
                    terminal["parent_geometry"]=True
                if sub is not None:
                    hint=[]
                    leaf,floor=sextic_cell(setup,root.weak_mask,sub,True,cover,paired,sparse_seconds,
                                           name if have_profile else None,
                                           coloring=shell if shell_case is not None else None,
                                           inherited_profile=external,split_hint=hint,
                                           template=sibling_moment(rows,ray_cache,i) if cell_rays else None,
                                           **(moment_options or {}))
                    if cell_rays:
                        remember_moment(ray_cache,i,leaf)
                    if is_candidate:
                        print(f"candidate subcell={i} force_curve_floor={float(lower)} sparse_certificate={leaf is not None} "
                              f"sparse_floor={None if floor is None else float(floor)}",flush=True)
                    if leaf is not None and (floor is None or floor>UPPER):
                        terminal["sparse_leaf"]=leaf
                    elif leaf is not None and floor is not None and floor>=lower and hint and sub[hint[0]][0]<hint[1]<sub[hint[0]][1]:
                        row["split"]=[hint[0],str(hint[1])]
                if sub is None or "sparse_leaf" in terminal:
                    rows[key]=terminal
                    made+=1
                    save(key,terminal)
                    print(f"graph={root.weak_mask} subcell={i} force_moment_closed",flush=True)
                    continue
            row.update(flags)
            if carry:
                row["parent_geometry"]=True
            rows[key] = row
            made += 1
            save(key,row)
            label="candidate" if is_candidate else (f"physical graph={physical}" if shell_case is None else f"shell topology={shell}")
            print(f"{label} subcell={i} depth={len(ancestors)} split={row.get('split')} "
                  f"dual_floor={float(result.lower)}",flush=True)
        else:
            row = rows[key]
            model = with_dual_slack(candidate_cut_model(base_model,row["cuts"]),slacks,check=validating,link_energy=link,energy_domains=domains)
            if "exterior" in row:
                require(is_candidate,"candidate exterior used in a physical graph")
                model=radial_exterior_model(model,candidate_reference()[1].distances,read_json(RADIAL_BALL))
        require("exterior" not in row or row["exterior"] is True,"invalid radial exterior premise")
        require(set(row)-{"curve_coefficients","split","parent_bins","exterior","parent_geometry","geometric_projection","face_support","normal_forces","joint_bins","graph_cover","linked_energy","cell_energy_bands"}=={"cuts","dual"},"unknown candidate partition receipt")
        dual = row["dual"]
        if audit is not None:
            audit(model)
        if root_value is not None:
            require(not dual["farkas"],"empty physical graph has no finite root-floor query")
            checker=sdp.replay_certificate if validating else sdp.certificate_bound
            value=checker(model,dual)
            if "curve_coefficients" in row:
                curve,_=curve_dual(model,dual,row["curve_coefficients"],replay=validating)
                value=max(value,curve)
            root_value.append(min(UPPER,value))
            return True
        if "split" in row:
            require(not dual["farkas"] and "curve_coefficients" in row,"missing parent energy budget")
            if prepared is not None and prepared[0] is model and prepared[1] is dual:
                support,slack=prepared[2:]
            else:
                collected=[]
                support=curve_support(model,dual,row["curve_coefficients"],replay=validating,slack_rows=collected)
                require(support is not None and len(collected)==1,"invalid parent support")
                slack=collected[0]
            e,cut = row["split"]
            children = loc._child_boxes(support,e,F(cut))
            geometry=parent_geometric_rows(model,dual,slack) if geometry_needed else ()
            pending.extend((2*i+1+j,children[j],(*ancestors,(model.box,slack,geometry))) for j in (1,0))
        elif "curve_coefficients" in row:
            lower=(curve_dual(model,dual,row["curve_coefficients"],replay=validating)[0]
                   if fresh_value is None else fresh_value)
            require(lower>UPPER,"open candidate curve leaf")
        else:
            checker=sdp.certificate_bound if building else sdp.replay_certificate
            lower=checker(model,dual) if fresh_value is None else fresh_value
            require(lower>(0 if dual["farkas"] else UPPER),"open candidate dual leaf")
    require(seen==set(rows),"unreachable inherited candidate subcells")
    return not deferred


def publish_inherited_floor(setup,mask,premises,box,floors,rows):
    row=rows.get("0",{})
    if box is None or "split" not in row or "dual" not in row or row["dual"]["farkas"]:
        return
    leaf={k:v for k,v in row.items() if k!="split"}
    observed=[]
    candidate_sublevel_partition(setup,box,floors,{"0":leaf},physical=mask,
                                 initial_dual=premises.get("ordered_force_root",False),
                                 proposal=True,root_value=observed)
    publish_graph_floor(mask,observed[0],{"root_domain":premises,"nodes":{"0":leaf},
                                         "rounds":0,"seven_floors":floors})


def publish_graph_floor(mask,value,tree):
    require(value<=UPPER,"an exclusion belongs in the whole-graph archive")
    floor=base.round_down(value)
    if floor>=value:
        floor-=F(1,10**9)
    # The live report selects worthwhile proposals; only replay can
    # establish the lower bound recorded in its successor.
    report=json.loads((RESULTS/"progress_morse8_rho3_report.json").read_text())
    prior=report["sublevel_graph_lower_bounds"].get(str(mask))
    if prior is None or floor<=F(prior):
        return
    directory=ARCHIVES/"partition_floors"
    old=[F(read_json(p)["threshold"]) for p in directory.glob(f"{mask}.*.json.gz")]
    if old and floor<=max(old):
        return
    path=directory/f"{mask}.colored.{floor.numerator}_{floor.denominator}.json.gz"
    directory.mkdir(exist_ok=True)
    require(not path.exists(),"root floor archive already exists")
    write_json(path,dict(tree,threshold=str(floor)))
    print(f"physical graph={mask} archived_root_floor={floor}",flush=True)


def inherited_physical_tree(setup,mask,seconds,budget,wall,cover,paired,*,moment_options=None,cell_rays=False):
    """Keep the force-dual budget through every split of an ordered physical graph."""
    instance=instance_from_setup(setup)
    path=ARCHIVES/"partitions"/f"{mask}.colored.json.gz"
    if path.is_file():
        return
    directory=CHECKPOINTS/f"physical_sublevel_{mask}.parts"
    directory.mkdir(exist_ok=True)
    premises_path=directory/"premises.json.gz"
    raw=sdp.initial_box(instance,mask)
    if premises_path.is_file():
        premises=read_json(premises_path)
    else:
        premises=sextic_premises(instance,mask,raw,True,cover,paired)
        write_json(premises_path,premises)
    box,_,_,_=sextic_domain(instance,mask,raw,premises)
    rows={p.name.removesuffix(".json.gz"):read_json(p) for p in directory.glob("[0-9]*.json.gz")}
    floors=selected_seven_floors(mask)
    def save(key,row):
        output=directory/f"{key}.json.gz"
        require(not output.exists(),"physical subcell has another writer")
        write_json(output,row)
    require(box is not None or not rows,"stored nodes below an empty physical root")
    done=box is None or candidate_sublevel_partition(setup,box,floors,rows,seconds=seconds,budget=budget,save=save,
          geometric_projection=True,physical=mask,initial_dual=premises.get("ordered_force_root",False),
          sextic=(cover,paired,seconds),deadline=monotonic()+wall,moment_options=moment_options,cell_rays=cell_rays)
    if not done:
        publish_inherited_floor(setup,mask,premises,box,floors,rows)
    if done:
        path.parent.mkdir(exist_ok=True)
        write_json(path,{"root_domain":premises,"nodes":rows,"rounds":0,"seven_floors":floors})
    print(f"physical graph={mask} inherited_nodes={len(rows)} closed={done}",flush=True)


def inherited_candidate_leaf(node,rows,floors,rounds):
    inner={"sublevel_partition":rows,"seven_floors":floors}
    exterior=any("exterior" in row or "radial_membership" in row for row in rows.values())
    receipt={"closure":"rigidity_ball" if exterior else "excluded_farkas","representative":0,
             "objective":"distance" if exterior else "energy",
             "lower":str(-evaluate_secant(read_json(RADIAL_BALL))) if exterior else None,
             "proof":{"ordered_rounds":rounds,"inner":inner}}
    kind="localized" if exterior else "farkas"
    return {"node":CertNode(node,kind,certificate=str(node)).to_json(),"receipt":receipt}


def candidate_envelope_sweep(node,budget,seconds,profiles=False):
    root,ref,_,_=candidate_reference()
    rounds=len(ordered_supports(ORDERED_BOX,ORDERED_BOX.stat().st_mtime_ns))
    jobs,_=candidate_frontier(root)
    end=monotonic()+seconds
    made=closed=0
    for i,cell in sorted(jobs,key=lambda j:sum(b-a for a,b in j[1])):
        if node is not None and node!=i:
            continue
        if made>=budget or monotonic()>end or stopping():
            break
        made+=1
        clipped=loc._clip_order(cell,root.order)
        if clipped is None:
            kind="order_infeasible"
            receipt={"closure":kind,"representative":None}
        else:
            model=candidate_model(root,clipped)
            obj=restrict_candidate_objective("energy",sdp.energy_model(model,ref.distances),rounds)
            inner=lower=None
            if obj is not None:
                row=propose_radial_envelope(root.instance,root.weak_mask,obj[0].box,root.weak_mask,candidate=True,profiles=profiles)
                if row is None:
                    print(f"candidate rank node={i} open",flush=True)
                    continue
                inner={"candidate_rank_envelope":row}
                lower=replay_candidate_dual("energy",obj,inner)
                require(lower is None or lower>UPPER,"open ordered envelope")
            kind="farkas" if lower is None else "dual"
            receipt={"closure":"excluded_farkas" if lower is None else "excluded_energy","representative":0,
                     "objective":"energy","lower":None if lower is None else str(lower),
                     "proof":{"ordered_rounds":rounds,"inner":inner}}
        publish_candidate_record(CHECKPOINTS/"localization",i,
                                 {"node":CertNode(i,kind,certificate=str(i)).to_json(),"receipt":receipt})
        closed+=1
        print(f"candidate rank node={i} closed",flush=True)
    if closed:
        pack_localization_prefix()
        remaining,next_id=candidate_frontier(root)
        if not remaining and not CANDIDATE.exists():
            localize(read_json(SETUP),seconds,next_id+1,True)
    print(f"candidate rank attempted={made} closed={closed}",flush=True)


class CandidateCellRows(Mapping):
    """Index saved subcells while keeping only a few of their dense duals in memory."""

    def __init__(self, snapshot, parts):
        self.parts = parts
        self.entries = read_json(snapshot) if snapshot.is_file() else {}
        self.split_ids = {int(k) for k, row in self.entries.items() if "split" in row}
        self.load = lru_cache(maxsize=6)(read_json)
        for part in parts.glob("*.json.gz"):
            key = part.name.removesuffix(".json.gz")
            row = self.load(part)
            require(str(int(key)) == key and (key not in self.entries or self.entries[key] == row),
                    "conflicting candidate subcell")
            self.entries[key] = part
            if "split" in row:
                self.split_ids.add(int(key))

    def __len__(self):
        return len(self.entries)

    def __iter__(self):
        return iter(self.entries)

    def __contains__(self, key):
        return key in self.entries

    def __getitem__(self, key):
        value = self.entries[key]
        return self.load(value) if isinstance(value, Path) else value

    def __setitem__(self, key, row):
        require(key not in self.entries, "candidate subcell already recorded")
        self.entries[key] = row
        if "split" in row:
            self.split_ids.add(int(key))

    def save(self, key, row):
        self.parts.mkdir(exist_ok=True)
        path = self.parts/f"{key}.json.gz"
        require(not path.exists() and self.entries[key] is row, "candidate subcell has another writer")
        write_json(path, row)
        self.entries[key] = path

    def write(self, path, record):
        # Preserve the canonical JSON layout. Per-cell files were already
        # serialized and can be copied directly into the enclosing object.
        def write(stream):
            level = 1 if path.is_relative_to(CHECKPOINTS) else 9
            with gzip.GzipFile(fileobj=stream,mode="wb",filename="",mtime=0,compresslevel=level) as data:
                def emit(value):
                    if value is self or isinstance(value,dict):
                        data.write(b"{")
                        for i, key in enumerate(sorted(value)):
                            data.write((b"," if i else b"")+json.dumps(key).encode()+b":")
                            item = self.entries[key] if value is self else value[key]
                            if value is self and isinstance(item,Path):
                                with gzip.open(item,"rb") as source:
                                    while chunk := source.read(1<<20):
                                        data.write(chunk)
                            elif value is self:
                                data.write(json.dumps(item,sort_keys=True,separators=(",",":")).encode())
                            else:
                                emit(item)
                        data.write(b"}")
                    else:
                        data.write(json.dumps(value,sort_keys=True,separators=(",",":")).encode())
                emit(record)
        atomic_archive(path,write)


def advance_inherited_candidate(setup,node,budget,seconds,publish_prefix=False,refinement_rounds=1,geometric_projection=False,sextic=None,*,
                                interval_floor=False,radial_probe=False,sensitivity_split=False,screen=False,moment_options=None):
    root,ref,_,_ = candidate_reference()
    jobs=dict(candidate_frontier(root)[0])
    require(node in jobs,"select an open candidate leaf")
    rounds = len(ordered_supports(ORDERED_BOX,ORDERED_BOX.stat().st_mtime_ns))
    obj = sdp.energy_model(candidate_model(root,loc._clip_order(jobs[node],root.order)),ref.distances)
    obj = restrict_candidate_objective("energy",obj,rounds)
    floors = selected_seven_floors(root.weak_mask)
    path = CHECKPOINTS/f"candidate_cell_budget_{node}.json.gz"
    rows=CandidateCellRows(path,path.with_suffix("").with_suffix(".parts"))
    directory=CHECKPOINTS/"localization"
    if publish_prefix:
        require(any("split" not in v for v in rows.values()),"no certified candidate subcells")
        path=ARCHIVES/"candidate_subcells"/f"{node}.{len(rows)}.json.gz"
        path.parent.mkdir(exist_ok=True)
        record={"parent":node,"ordered_rounds":rounds,"seven_floors":floors,"rows":rows}
        if path.is_file():
            require(read_json(path)==record,"conflicting candidate subcell prefix")
        else:
            rows.write(path,record)
        print(f"candidate node={node} archived_subcells={len(rows)}",flush=True)
        return
    if candidate_sublevel_partition(setup,obj[0].box,floors,rows,seconds=seconds,budget=budget,
                                   save=rows.save,refinement_rounds=refinement_rounds,geometric_projection=geometric_projection,sextic=sextic,
                                   interval_floor=interval_floor,radial_probe=radial_probe,sensitivity_split=sensitivity_split,
                                   screen=screen,moment_options=moment_options):
        publish_candidate_record(directory,node,inherited_candidate_leaf(node,rows,floors,rounds),writer=rows.write)
        del rows
        pack_localization_prefix()
        frontier,next_id=candidate_frontier(root)
        if not frontier and not CANDIDATE.is_file():
            localize(setup,seconds,next_id+1,True)
    else:
        print(f"candidate node={node} recorded_subcells={len(rows)} open",flush=True)


def candidate_paired_leaf(setup,seconds,job,*,radial_probe=False,screen=False):
    i,box=job
    saved=CHECKPOINTS/f"candidate_paired_{i}.json.gz"
    domain=[list(map(str,b)) for b in box]
    if saved.exists():
        cached=read_json(saved)
        require(cached["box"]==domain,"saved candidate pair has a different domain")
        if ("split" not in cached["result"] or "closed_children" in cached["result"]
                or (not radial_probe and cached.get("seconds",0)>=seconds)):
            return cached["result"]
    record=candidate_energy_leaf(setup,seconds,job,True,True,radial_probe=radial_probe,screen=screen)
    if "split" in record:
        edge,cut=record["split"]
        root=candidate_reference()[0]
        children=loc._child_boxes(loc._clip_order(box,root.order),edge,F(cut))
        pair=[]
        for child in children:
            result=candidate_energy_leaf(setup,seconds,(i,child),True,True,radial_probe=radial_probe,screen=screen)
            if "split" in result:
                write_json(saved,{"box":domain,"seconds":seconds,"result":record})
                return record
            pair.append(result)
        record=dict(record,closed_children=pair)
    write_json(saved,{"box":domain,"result":record})
    return record


def publish_candidate_record(directory,node,record,closed=None,*,writer=write_json):
    require(not (directory/f"{node}.json.gz").exists(),"candidate node already recorded")
    root=CertNode.from_json(record["node"])
    require(root.node_id==node,"candidate record ID differs")
    children=[]
    if closed is not None:
        require(root.kind=="split" and len(closed)==2,"invalid completed candidate pair")
        for key,child in zip(root.children,closed,strict=True):
            original=CertNode.from_json(child["node"])
            require(original.kind!="split" and "receipt" in child and not (directory/f"{key}.json.gz").exists(),
                    "candidate child is open or already recorded")
            children.append((key,dict(child,node=replace(original,node_id=key,certificate=str(key)).to_json())))
    # Once its parent exists, a restart can resume either missing child.
    writer(directory/f"{node}.json.gz",record)
    for key,child in children:
        write_json(directory/f"{key}.json.gz",child)


def advance_candidate_frontier(pool,setup,workers,budget,seconds,*,close_only=False,subtree=None,energy_first=False,refine=False,inherit=False,paired=False,
                               radial_probe=False,screen=False):
    from collections import deque
    directory = CHECKPOINTS/"localization"
    directory.mkdir(parents=True,exist_ok=True)
    inst = instance_from_setup(setup)
    root = candidate_root(inst,setup["candidate"],setup["witness"])
    baseline = construct_rigidity(setup)
    localization_rigidity(baseline,True)
    premises = {"instance":branch._instance_json(inst),"mask":root.weak_mask,
                "order":[list(p) for p in root.order],"rigidity":baseline}
    context = directory/"premises.json.gz"
    if context.is_file():
        require(read_json(context)==premises,"candidate frontier premises differ")
    else:
        write_json(context,premises)
    jobs,next_id = candidate_frontier(root)
    if subtree is not None:
        require(type(subtree) is int and 0<=subtree<next_id,"unknown candidate subtree")
        stack=[subtree]
        wanted=set()
        while stack:
            i=stack.pop()
            p=directory/f"{i}.json.gz"
            if not p.exists():
                wanted.add(i)
            else:
                node=CertNode.from_json(read_json(p)["node"])
                if node.kind=="split":
                    stack.extend(node.children)
        jobs=[job for job in jobs if job[0] in wanted]
    # Consume the narrowest currently open boxes first. Children join the
    # back of the queue, so every initially open box still gets a turn.
    deferrals=CHECKPOINTS/"candidate_frontier_deferrals.json.gz"
    attempts=Counter(read_json(deferrals)) if close_only and deferrals.is_file() else Counter()
    queue=deque(sorted(jobs,key=lambda job:(attempts[str(job[0])],sum(b-a for a,b in job[1]))))
    futures={}
    made=0
    deferred=0
    while queue or futures:
        while queue and len(futures)<workers and made<budget and not stopping():
            i,box=queue.popleft()
            if paired or (energy_first and (CHECKPOINTS/f"candidate_paired_{i}.json.gz").exists()):
                f=pool.submit(candidate_paired_leaf,setup,seconds,(i,box),radial_probe=radial_probe,screen=screen)
            elif energy_first:
                f=pool.submit(candidate_energy_leaf,setup,seconds,(i,box),close_only or refine,inherit,radial_probe=radial_probe,screen=screen)
            else:
                f=pool.submit(localize,setup,seconds,0,True,job=(i,box))
            futures[f]=i,box
            made+=1
        if not futures:
            break
        done,_=wait(futures,return_when=FIRST_COMPLETED)
        for f in done:
            i,box=futures.pop(f)
            record=f.result()
            closed=None
            if "split" in record:
                if close_only and "closed_children" not in record:
                    deferred+=1
                    attempts[str(i)]+=1
                    write_json(deferrals,attempts)
                    trial=record.get("trial_floor")
                    print(f"candidate node={i} open frontier={len(queue)+len(futures)+deferred}"
                          f" trial_floor={None if trial is None else float(F(trial))}",flush=True)
                    continue
                edge,cut=record["split"]
                clipped=loc._clip_order(box,root.order)
                children=loc._child_boxes(clipped,edge,F(cut))
                node=CertNode(i,"split",(next_id,next_id+1),edge,F(cut))
                closed=record.get("closed_children")
                record={"node":node.to_json()}
                if closed is None:
                    if energy_first:
                        queue.extendleft(reversed(tuple(zip(node.children,children,strict=True))))
                    else:
                        queue.extend(zip(node.children,children,strict=True))
                next_id+=2
            publish_candidate_record(directory,i,record,closed)
            print(f"candidate node={i} {record['node']['kind']} frontier={len(queue)+len(futures)+deferred}",flush=True)
    pack_localization_prefix()
    if not queue and not deferred and not CANDIDATE.exists() and not candidate_frontier(root)[0]:
        localize(setup,seconds,next_id+1,True)


def has_exclusion(mask):
    if (ARCHIVES/"shell_rank"/f"graph_{mask}.json.gz").is_file() or (ARCHIVES/"shell_trees"/f"graph_{mask}_{mask}.json.gz").is_file():
        return True
    scalar=ARCHIVES/"physical_shells"/f"{mask}.scalar.json.gz"
    if scalar.is_file():
        missing=set(range(EDGE_COUNT-mask.bit_count()+1))-set(map(int,read_json(scalar)))
        for count in tuple(missing & {0,1,2,3}):
            path=scalar.with_name(f"{mask}.{count}.json.gz")
            if path.is_file() and set(map(int,read_json(path)))==set(physical_shell_orbits(mask,count)):
                missing.remove(count)
        if not missing:
            return True
    profile=ARCHIVES/"profile_roots"/f"{mask}.json.gz"
    if profile.exists():
        floor=read_json(profile)["floor"]
        if floor is None or F(floor)>UPPER:
            return True
    if any((ARCHIVES/"partitions"/f"{mask}.{mode}.json.gz").exists() for mode in ("force","colored")):
        return True
    chain = ARCHIVES/"force_chains"/f"{mask}.json.gz"
    if chain.is_file():
        value=read_json(chain)["floor"]
        if value is None or F(value)>UPPER:
            return True
    if mask==131:
        plane=ARCHIVES/"triangle_plane.json.gz"
        if plane.is_file() and F(read_json(plane)["floor"])>UPPER:
            return True
    if any(exclusion_path(mask,stage).is_file() for stage in STAGES):
        return True
    if (ARCHIVES/"polished"/f"{mask}.json.gz").is_file() or (ARCHIVES/f"{mask}.symmetric.json.gz").is_file():
        return True
    for suffix in ("moment_cover","mean_cover","coarse_moment","slack_floor","angular_floor"):
        cover=ARCHIVES/f"{mask}.{suffix}.json.gz"
        if cover.is_file() and F(read_json(cover)["floor"])>UPPER:
            return True
    fragments=ARCHIVES/"seven_moment_fragments.json.gz"
    if fragments.exists() and mask in seven_exclusions(fragments,fragments.stat().st_mtime_ns):
        return True
    path = ARCHIVES/"root_bounds"/f"{mask}.json.gz"
    if path.is_file():
        floor = read_json(path)["floor"]
        if floor is None or F(floor)>UPPER:
            return True
    path = ARCHIVES/f"{mask}.extrema.json.gz"
    if path.is_file() and read_json(path)[-1]["box"] is None:
        return True
    if mask==0:
        histogram=ARCHIVES/"long_pair_counts.json.gz"
        if histogram.exists():
            rows=read_json(histogram)["rows"]
            open_counts={k for k,row in enumerate(rows) if F(row["floor"])<=UPPER}
            if open_counts and (ARCHIVES/"shell_rank").is_dir():
                for k in tuple(open_counts):
                    if k>9:
                        continue
                    path=ARCHIVES/"shell_rank"/f"count_{k}.json.gz"
                    covered=set(map(int,read_json(path))) if path.is_file() else set()
                    covered.update(int(p.name.removesuffix(".json.gz").split("_")[-1])
                                   for p in (ARCHIVES/"shell_trees").glob(f"count_{k}_*.json.gz"))
                    if covered and covered=={g for g,_ in census.burnside_census(N,k) if g.bit_count()==k}:
                        open_counts.remove(k)
            if not open_counts:
                return True
        intervals=diameter_intervals(instance_from_setup(read_json(SETUP)))
        cells=[ARCHIVES/"diameter"/f"{i}.json.gz" for i in range(len(intervals))]
        return all(p.exists() and F(read_json(p)["floor"])>UPPER for p in cells)
    return False


def pack_localization_prefix():
    import fcntl
    directory=CHECKPOINTS/"localization"
    with (directory/"premises.json.gz").open("rb") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        pack_candidate_journal(directory)


def matching_extension_nodes(path,paths,archived):
    """Compare a canonical extension to its journal without expanding two dense duals."""
    found=set()
    with gzip.open(path,"rb") as stream:
        if stream.read(1)!=b"{":
            return None
        while stream.read(1)==b'"':
            label=bytearray()
            char=stream.read(1)
            while char and char.isdigit():
                label.extend(char)
                char=stream.read(1)
            if not label or char!=b'"' or stream.read(1)!=b":":
                return None
            i=int(label)
            if str(i).encode()!=label or i in found or i in archived or i not in paths:
                return None
            with gzip.open(paths[i],"rb") as source:
                while chunk:=source.read(1<<20):
                    if stream.read(len(chunk))!=chunk:
                        return None
            found.add(i)
            separator=stream.read(1)
            if separator==b"}":
                return found if stream.read(1)==b"" else None
            if separator!=b",":
                break
    return None


def write_candidate_extension(path,entries):
    def write(stream):
        with gzip.GzipFile(fileobj=stream,mode="wb",filename="",mtime=0,compresslevel=9) as data:
            data.write(b"{")
            for j,key in enumerate(sorted(entries)):
                data.write((b"," if j else b"")+b'"'+key.encode()+b'":')
                with gzip.open(entries[key],"rb") as source:
                    while chunk:=source.read(1<<20):
                        data.write(chunk)
            data.write(b"}")
    atomic_archive(path,write)


def pack_candidate_journal(directory):
    paths = {int(p.name.split(".")[0]):p for p in directory.glob("[0-9]*.json.gz")}
    premises=read_json(directory/"premises.json.gz")
    rigidity=read_json(RIGIDITY_EXTENSION if RIGIDITY_EXTENSION.is_file() else RIGIDITY)
    archived=set()
    def compare(records):
        for key,record in records.items():
            i=int(key)
            require(str(i)==key and i not in archived and i in paths and read_json(paths[i])==record,
                    "candidate journal changed an archived node")
            archived.add(i)
    if PREFIX.exists():
        previous=read_json(PREFIX)
        require(previous["premises"]==premises and previous["rigidity"]==rigidity,
                "candidate journal changed its archived premises")
        compare(previous["nodes"])
        del previous
        for path in localization_extensions():
            matched=matching_extension_nodes(path,paths,archived)
            if matched is None:
                # Earlier writers may have used different JSON whitespace.
                compare(read_json(path))
            else:
                archived.update(matched)
    nodes = {}
    visited=set()
    pending = [0]
    while pending:
        i = pending.pop()
        if i not in paths:
            continue
        if i in archived:
            node=candidate_journal_node(paths[i],paths[i].stat().st_mtime_ns)
        else:
            # Validate one new complete JSON object at a time before publishing.
            node=CertNode.from_json(read_json(paths[i])["node"])
        require(node.node_id==i and i not in visited,"invalid candidate journal")
        visited.add(i)
        if i not in archived:
            nodes[str(i)]=paths[i]
        if node.kind == "split":
            pending.extend(node.children)
    require(archived<=visited,"candidate extension lost an archived node")
    if PREFIX.exists():
        if nodes:
            path = (ARCHIVES/f"localization_extension_{min(map(int,nodes))}.json.gz"
                    if PREFIX_EXTENSION.is_file() else PREFIX_EXTENSION)
            require(not path.exists(),"candidate extension name already exists")
            write_candidate_extension(path,nodes)
    else:
        write_json(PREFIX,{"premises":premises,"nodes":{k:read_json(p) for k,p in nodes.items()},"rigidity":rigidity})
    print(f"archived {len(visited)} candidate journal records",flush=True)


def localization_extensions():
    return sorted(ARCHIVES.glob("localization_extension*.json.gz"))


def main():
    global STOP
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", choices=("setup", "subclusters", "caps", "candidate", "exclusions", "symmetric", "fragment-moments", "fragment-cover", "weights", "extrema", "root-bounds", "polished", "checkpoint", "candidate-frontier", "candidate-bounds", "secant-ball", "radial-rigidity", "profile-root", "shell-rank", "shell-tree", "physical-shells", "diameter", "colored-tree", "force-tree", "all"),
                        default="all")
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--mem-limit-gib",type=int,choices=range(1,9),
                        help="serial address-space limit, capped by the inherited limit")
    parser.add_argument("--force-projections",action="store_true",help="share projected force residuals on each physical cell")
    parser.add_argument("--force-covariance",action="store_true",help="add PSD blocks for the projected force residuals")
    parser.add_argument("--stationary-extents",action="store_true",help="bound root coordinates by stationary SDP duals")
    parser.add_argument("--angular",action="store_true",help="add angular Gram blocks on vertex stars")
    parser.add_argument("--planes",action="store_true",help="add transverse Gram blocks on selected axes")
    parser.add_argument("--nodes", type=int, default=120)
    parser.add_argument("--localization-nodes", type=int, default=10000)
    parser.add_argument("--seconds-per-node", type=float, default=8)
    parser.add_argument("--force", action="store_true", help="resume open trees with curved force rows")
    parser.add_argument("--strengthen", action="store_true",
                        help="add Radon box contraction and spectral cuts to the force search")
    parser.add_argument("--fragment-support", action="store_true",
                        help="contract edge intervals using proved graph-specific fragment budgets")
    parser.add_argument("--candidate-lifts", action="store_true",
                        help="add Radon contraction and adaptive Morse lift rows to candidate distance solves")
    parser.add_argument("--candidate-energy",action="store_true",help="use the energy relaxation first on frontier cells away from the reference")
    parser.add_argument("--close-only",action="store_true",help="check candidate frontier leaves without subdividing unresolved boxes")
    parser.add_argument("--candidate-subtree",type=int,help="work on the frontier below one existing candidate node")
    parser.add_argument("--candidate-leaves",type=int,nargs="+",
                        help="resume disjoint candidate leaves sequentially, sharing the native moment profile")
    parser.add_argument("--inherited-marginals",action="store_true",help="add verified root moment budgets and projected force cuts to candidate energy leaves")
    parser.add_argument("--publish-cell-prefix",action="store_true",help="archive certified subcells of an open candidate leaf")
    parser.add_argument("--cell-marginals",action="store_true",help="carry parent dual budgets into child cells")
    parser.add_argument("--candidate-paired-splits",action="store_true",help="retain a candidate split only after proving both children")
    parser.add_argument("--parallel-leaves",action="store_true",help="share one polished graph's pending subtrees among workers")
    parser.add_argument("--partition-floor",type=F,default=UPPER,help="certify a weaker graph lower bound on every partition leaf")
    parser.add_argument("--publish-subtree",type=int,action="append",help="archive complete partition subtrees with their root paths")
    parser.add_argument("--partition-subtree",type=int,action="append",help="extend the selected force subtrees in their independent journals")
    parser.add_argument("--source-ceiling",type=F,help="reuse a partial force cover proved on a larger energy sublevel")
    parser.add_argument("--seed-floor",type=F,help="try the splits and dual weights of a verified smaller conditional floor")
    parser.add_argument("--breadth-first",action="store_true",help="visit the shallowest unfinished partition cells first")
    parser.add_argument("--shell-force",action="store_true",help="use the cell stabilizer and projected forces on shell or physical graph domains")
    parser.add_argument("--shifted-rank",action="store_true",help="optimize diagonal Gram shifts at shell tree roots")
    parser.add_argument("--shell-topology",type=int,action="append",help="restrict a count tree to one canonical shell mask")
    parser.add_argument("--shell-bundle",action="store_true",help="combine overlapping subset rank bounds in shell trees")
    parser.add_argument("--sparse-sextic",action="store_true",help="use selected sixth-degree rank and radial tensor moments")
    parser.add_argument("--propagate-embedded-cover",type=int,nargs=2,metavar=("SIZE","CODE"),
                        help="propagate a shared-distance cover for occurrences of a heptamer")
    parser.add_argument("--paired-fragment-energies",action="store_true",help="use simultaneous embedded deletion bounds")
    parser.add_argument("--contract-geometric-budget",action="store_true",help="project the rank and stationary virial budget")
    parser.add_argument("--geometric-budget",action="store_true",help="retain native scalar squares and conditional fragment floors in force partitions")
    parser.add_argument("--interval-floor",action="store_true",help="try exact edge energy intervals before candidate modeling")
    parser.add_argument("--radial-probe",action="store_true",help="probe the exterior of every intersecting candidate cell")
    parser.add_argument("--sensitivity-split",action="store_true",help="split candidate supports by width times gamma variation")
    parser.add_argument("--screen-closure-duals",action="store_true",help="screen only optional radial closure proposals")
    parser.add_argument("--compact-moments","--compact",action="store_true",help="use five anchor minors and a central star in sparse sextics")
    parser.add_argument("--moment-localizers",action="store_true",help="add two-element edge, order and star localizers")
    parser.add_argument("--virial-localizers",action="store_true",help="add two-element signed virial localizers")
    parser.add_argument("--cell-rays",action="store_true",help="transfer sibling duals and Gram rays inside colored trees")
    parser.add_argument("--rank-envelope",action="store_true",help="combine rank-distance cuts and fragment energies in the radial LP")
    parser.add_argument("--rank-distance-cuts",action="store_true",help="localize colored moments by clique rank distances")
    parser.add_argument("--shell-cuts",action="store_true",help="refine force partition nodes with certified subset Gram rank rows")
    parser.add_argument("--graph-seconds", type=float, default=90,
                        help="wall-clock budget per graph in each branching pass")
    parser.add_argument("--mask", type=int, action="append",
                        help="restrict an exclusions run to these graph masks")
    parser.add_argument("--area",action="store_true",help="strengthen open force roots with exterior Gram and adaptive cuts")
    parser.add_argument("--local-gram",action="store_true",help="add distance and force weighted Gram cuts to --area root bounds")
    parser.add_argument("--seven-moments",action="store_true",help="use archived graph-specific seven-vertex moment bounds")
    parser.add_argument("--curve-dual",action="store_true",help="tighten archived root duals on the exact univariate Morse curves")
    parser.add_argument("--moment-support",action="store_true",help="intersect force roots with exact marginal slack supports")
    parser.add_argument("--curve-rounds",type=int,default=0,help="repeatedly bound individual ordered edges by their scalar dual slack")
    parser.add_argument("--moment-backend",choices=("clarabel","dsdp"),default="clarabel")
    parser.add_argument("--long-pair-counts",action="store_true",help="partition the all-strong graph by the number of squared distances above 9/4")
    parser.add_argument("--count-cell",type=int,action="append",help="select a long-pair count to strengthen")
    parser.add_argument("--moment-block-size",type=int,help="largest principal Gram block in a moment proposal")
    parser.add_argument("--moment-cells",type=int,default=1,help="partition an automorphism-fixed edge into up to 16 intervals")
    parser.add_argument("--orbit-mean",action="store_true",help="partition by the mean squared distance of an invariant edge orbit")
    parser.add_argument("--mean-power",type=int,choices=range(1,5),default=3,help="cluster orbit mean cuts toward their lower endpoint")
    parser.add_argument("--refine-marginals",action="store_true",help="sample near minima of the previous marginal dual curves")
    parser.add_argument("--slack-contract",action="store_true",help="contract orbit supports using the previous cell dual")
    parser.add_argument("--geometry-lifts",action="store_true",help="localize invariant squares by simplex volumes and edge products")
    parser.add_argument("--packing-lifts",action="store_true",help="use sphere averages of plane-wave squared norms")
    parser.add_argument("--exterior-lifts",action="store_true",help="add area, volume and cubic harmonic Grams to colored moments")
    parser.add_argument("--coarse-orbits",action="store_true",help="average under a larger group with exact weak-edge counts per orbit")
    parser.add_argument("--triangle-plane",action="store_true",help="partition graph 131 by the signs of five satellite heights")
    parser.add_argument("--axial-moments",action="store_true",help="include projected forces in fourth-degree moment searches")
    parser.add_argument("--diameter-cell",type=int,action="append",help="select a longest-edge cell by index")
    parser.add_argument("--rounds", type=int, default=1, help="number of branch-and-bound passes")
    parser.add_argument("--cap-jobs", type=int, default=200, help="budget for nonstationary capped fragments")
    args = parser.parse_args()
    require(args.mem_limit_gib is None or args.workers==1,"--mem-limit-gib requires --workers 1")
    projected = None
    if args.force_projections or args.force_covariance:
        require(args.phase in ("symmetric","colored-tree") and args.moment_backend=="clarabel" and
                args.moment_cells==1 and not any((args.force,args.strengthen,args.exterior_lifts,
                args.axial_moments,args.seven_moments,args.coarse_orbits,args.long_pair_counts,
                args.triangle_plane,args.slack_contract,args.refine_marginals,args.moment_localizers,
                args.moment_block_size,args.rank_distance_cuts,args.rank_envelope,args.cell_rays,
                args.propagate_embedded_cover,args.contract_geometric_budget)),
                "projected forces require a physical symmetric root or colored partition")
        projected = dict(force_covariance=args.force_covariance,angular=args.angular,
                         stationary_extents=args.stationary_extents,planes=args.planes,
                         sparse_sextic=args.sparse_sextic,virial_localizers=args.virial_localizers)
    require(projected or not (args.stationary_extents or args.angular or args.planes),
            "stationary extents, angular and plane Grams require --force-projections")
    require(not (args.interval_floor or args.sensitivity_split) or (args.phase=="candidate-frontier" and args.cell_marginals),
            "interval floors and sensitivity splits require candidate subcells")
    require(not (args.radial_probe or args.screen_closure_duals) or (args.phase=="candidate-frontier" and
            (args.cell_marginals or args.candidate_paired_splits or args.candidate_energy and args.inherited_marginals)),
            "radial probes require inherited candidate energy bounds")
    require(not (args.compact_moments or args.moment_localizers or args.virial_localizers) or args.sparse_sextic or projected,
            "compact moments and cell localizers require sparse sextic")
    require(not (args.moment_localizers or args.virial_localizers) or args.moment_block_size!=1,
            "two-element localizers require a block size of at least two")
    require(not args.cell_rays or (args.phase=="colored-tree" and (args.sparse_sextic or not args.force)),
            "sibling transfer requires colored moment cells")
    moment_options=dict(compact=args.compact_moments,block_size=args.moment_block_size,
                        moment_localizers=args.moment_localizers,virial_localizers=args.virial_localizers,
                        rank_cuts=args.rank_distance_cuts,envelope=args.rank_envelope)
    require(not args.geometric_budget or (args.phase=="force-tree" and args.inherited_marginals and args.shell_cuts)
            or (args.phase in ("shell-tree","colored-tree") and args.shell_force and args.sparse_sextic
                and args.cell_marginals and args.contract_geometric_budget and args.inherited_marginals),
            "geometric budgets need an inherited force or fixed shell partition")
    require(not args.sparse_sextic or ((args.phase in ("colored-tree","shell-tree","force-tree") or
            (args.phase=="symmetric" and projected) or
            args.phase=="candidate-frontier" and args.cell_marginals) and args.workers==1
            and (args.phase!="force-tree" or (args.shell_force and args.geometric_budget and args.partition_floor==UPPER))
            and not (args.rank_envelope and args.phase=="candidate-frontier" or args.shifted_rank or args.publish_cell_prefix)
            and (not args.force or args.phase=="colored-tree" and args.partition_floor==UPPER and args.contract_geometric_budget)),
            "sparse sextic requires a serial cell partition")
    require((not args.propagate_embedded_cover or args.sparse_sextic) and
            (not args.contract_geometric_budget or args.sparse_sextic or args.phase=="candidate-frontier" and args.cell_marginals
             or args.phase=="force-tree" and args.geometric_budget and args.partition_floor<UPPER),
            "embedded and geometric budgets require sparse sextic")
    require(not args.paired_fragment_energies or args.propagate_embedded_cover,"paired energies require a fragment cover")
    require(args.propagate_embedded_cover is None or args.propagate_embedded_cover[0]==7,"select a heptamer cover")
    require(not args.rank_envelope or args.phase in ("shell-tree","candidate-frontier","colored-tree"),
            "radial envelopes need a shell, candidate or colored tree")
    require(not args.rank_distance_cuts or args.phase in ("colored-tree","shell-tree"),"rank-distance cuts require colored cells")
    require(not args.publish_cell_prefix or (args.cell_marginals and args.phase=="candidate-frontier") or
            (args.phase=="shell-tree" and len(args.count_cell or [])==len(args.shell_topology or [])==1),
            "select one candidate leaf or shell topology for prefix publication")
    require(not args.publish_subtree or args.phase in ("force-tree","colored-tree"),"subtree publication needs a partition")
    require(args.partition_subtree is None or args.phase=="force-tree","partition subtree requires a force tree")
    require(args.source_ceiling is None or args.phase in ("force-tree","fragment-cover"),"source ceiling needs a force partition")
    require(not args.cell_marginals or args.phase in ("candidate-frontier","force-tree") or
            (args.phase=="shell-tree" and args.shell_force) or (args.phase=="colored-tree" and (args.force or args.shell_force)),
            "cell marginals need a candidate or force tree")
    require(not args.shell_bundle or args.phase=="shell-tree","shell bundles require shell trees")
    require(not args.shell_cuts or args.phase=="force-tree","shell cuts require a force tree")
    require(not args.curve_dual or args.phase=="root-bounds","curve duals require root bounds")
    require(not args.slack_contract or args.phase=="symmetric","slack contraction requires a moment search")
    require(not args.triangle_plane or (args.phase=="symmetric" and args.mask==[131] and not args.coarse_orbits
            and args.moment_cells==1 and not args.strengthen),"triangle-plane requires the fourth-degree graph 131 search")
    require(not args.long_pair_counts or (args.phase=="symmetric" and not (set(args.mask or [])-{0})
            and args.moment_cells==1 and not args.coarse_orbits),"long-pair counts require the all-strong moment phase")
    require(not args.count_cell or ((args.long_pair_counts or args.phase in ("shell-rank","shell-tree","physical-shells")) and set(args.count_cell)<=set(range(EDGE_COUNT+1))),
            "unexpected long-pair count cell")
    require(not args.coarse_orbits or (args.phase=="symmetric" and args.moment_cells==1
            and not (args.geometry_lifts or args.packing_lifts or args.axial_moments or args.exterior_lifts or args.strengthen)),
            "coarse orbits use an unsplit fourth-degree moment search")
    require(not args.exterior_lifts or args.phase in ("symmetric","fragment-moments"),"exterior lifts require moments")
    require(not args.axial_moments or args.phase=="symmetric","axial lifts require a stationary moment search")
    require(args.partition_floor==UPPER or (args.partition_floor<UPPER and args.phase in ("force-tree","colored-tree")),
            "partition floor must be at most the exclusion ceiling")
    require(not args.candidate_energy or args.phase=="candidate-frontier","candidate energy search needs the frontier")
    require(not args.close_only or args.phase=="candidate-frontier","--close-only requires candidate-frontier")
    require(not args.candidate_paired_splits or (args.phase=="candidate-frontier" and args.close_only),
            "paired candidate splitting requires a close-only frontier")
    require(not args.shifted_rank or args.phase=="shell-tree","shifted rank requires a shell tree")
    require(not args.shell_force or args.phase=="shell-tree" or
            (args.phase=="force-tree" and args.cell_marginals and args.partition_floor==UPPER)
            or (args.phase=="colored-tree" and args.geometric_budget and args.sparse_sextic
                and not args.force and args.partition_floor==UPPER),
            "shell force needs a shell tree or an inherited physical exclusion")
    require(not args.shell_topology or (args.phase=="shell-tree" and args.count_cell and not args.mask),
            "a shell topology needs its count")
    require(not args.inherited_marginals or args.phase in ("candidate-frontier","force-tree","colored-tree","shell-tree"),"unsupported marginal source")
    require(args.candidate_subtree is None or args.phase=="candidate-frontier","candidate subtree requires frontier search")
    require(not args.candidate_leaves or (args.phase=="candidate-frontier" and args.cell_marginals
            and args.candidate_subtree is None and not args.rank_envelope and args.workers==1
            and len(set(args.candidate_leaves))==len(args.candidate_leaves)),"invalid serial candidate batch")
    require(not args.parallel_leaves or (args.phase=="polished" and args.mask and len(args.mask)==1),
            "parallel polished leaves require one explicit graph")
    force_cuts=args.phase=="polished" or (args.area and args.phase=="root-bounds")
    require(not args.moment_support or (args.phase=="root-bounds" and args.area and not args.curve_dual),
            "moment support requires a strengthened force root")
    require(args.curve_rounds>=0 and (not args.curve_rounds or (args.phase=="root-bounds" and
            args.mask and not args.curve_dual and not args.moment_support)), "force chains require explicit root masks")
    require(not args.local_gram or force_cuts,"local Gram cuts require polished or strengthened force roots")
    require(not args.seven_moments or force_cuts or args.phase in ("fragment-moments","symmetric"),
            "inductive moment cuts require a force or moment search")
    require((args.moment_block_size is None or args.moment_block_size>0)
            and (not args.diameter_cell or args.phase=="diameter"),"invalid moment search settings")
    require(1<=args.moment_cells<=16 and (args.moment_cells==1 or args.phase in ("symmetric","fragment-cover") or
            (args.phase=="fragment-moments" and args.orbit_mean)),
            "--moment-cells requires an invariant moment search")
    require(not args.orbit_mean or args.moment_cells>1,"orbit mean partition requires at least two cells")
    require(not (args.geometry_lifts or args.packing_lifts) or (args.strengthen and args.phase=="symmetric" and args.moment_cells==1
            and all(m==0 for m in (args.mask or [0]))),"geometric lifts require strengthened all-strong moments")
    require(args.nodes > 0 and args.localization_nodes > 0 and args.seconds_per_node > 0
            and args.rounds > 0 and args.cap_jobs > 0 and args.graph_seconds > 0,
            "search limits must be positive")
    require(not args.strengthen or args.force or args.phase in ("symmetric","diameter","fragment-moments"),
            "strengthened exclusion trees require force constraints")
    require(not args.fragment_support or args.strengthen, "--fragment-support requires --strengthen")
    require(not args.mask or args.phase in ("exclusions","symmetric","extrema","root-bounds","polished","fragment-moments","fragment-cover","colored-tree","force-tree","profile-root","shell-rank","shell-tree","physical-shells"), "--mask requires an exclusion phase")
    context = get_context("fork")
    STOP = context.RawValue("b", 0)
    signal.signal(signal.SIGINT, request_stop)
    limit = (6 << 30) // (args.workers + 1) if args.workers > 1 else 4 << 30
    if args.sparse_sextic:
        limit=6_000_000_000
    if args.mem_limit_gib is not None:
        limit=args.mem_limit_gib << 30
    soft, hard = getrlimit(RLIMIT_AS)
    setrlimit(RLIMIT_AS, (limit if soft < 0 else min(limit, soft), hard))
    (ARCHIVES / "exclusion").mkdir(parents=True, exist_ok=True)
    CHECKPOINTS.mkdir(parents=True, exist_ok=True)
    setup = prepare()
    if args.phase=="radial-rigidity":
        construct_radial_rigidity(setup)
        return
    if args.phase=="secant-ball":
        construct_secant_ball()
        return
    if args.phase in ("checkpoint","setup","all"):
        write_json(ARCHIVES/"descent.json.gz",deletion_descent(instance_from_setup(setup)))
    if args.phase == "checkpoint":
        pack_localization_prefix()
        return
    if args.phase == "setup":
        localization_rigidity(construct_rigidity(setup), args.candidate_lifts)
        if args.candidate_lifts and not NEWTON.is_file():
            build_force_inverse()
        return
    if args.phase == "candidate":
        try:
            localize(setup, args.seconds_per_node, args.localization_nodes, args.candidate_lifts)
        finally:
            if (CHECKPOINTS/"localization"/"premises.json.gz").is_file():
                pack_localization_prefix()
        return
    instance = instance_from_setup(setup)
    short_cut = instance.r_min if args.fragment_support else None
    candidate = setup["candidate"]
    masks = survivor_masks(setup)
    if projected:
        require(all(m in masks and m!=candidate for m in args.mask or [0]),
                "select a surviving non-candidate graph for projected forces")
    if args.phase=="fragment-cover":
        require(args.workers==1 and args.mask and args.source_ceiling is not None,"select a fragment and energy cap")
        for code in args.mask:
            construct_heptamer_cover(instance,code,args.source_ceiling,args.moment_cells,args.seconds_per_node)
        return
    if args.phase=="fragment-moments":
        fragment_moments(setup,args.mask or [0],args.strengthen,args.moment_backend,args.moment_block_size,
                         args.seven_moments,args.moment_cells,args.mean_power,args.refine_marginals,args.exterior_lifts)
        return
    candidate_moment=args.phase=="symmetric" and args.moment_cells==1 and not (args.slack_contract or args.coarse_orbits)
    require(not args.mask or set(args.mask) <= (set(masks) if args.phase in ("root-bounds","extrema") or candidate_moment
                                               else set(masks)-{candidate}), "unknown exclusion mask")
    if args.rank_envelope and args.phase=="candidate-frontier":
        candidate_envelope_sweep(args.candidate_subtree,args.nodes,args.graph_seconds,args.inherited_marginals)
        return
    if args.cell_marginals and args.phase=="candidate-frontier":
        require(args.candidate_subtree is not None or args.candidate_leaves,"select candidate leaves")
        for node in args.candidate_leaves or [args.candidate_subtree]:
            if stopping():
                break
            print(f"candidate parent={node}",flush=True)
            moment=(args.propagate_embedded_cover,args.paired_fragment_energies,args.seconds_per_node) if args.sparse_sextic else None
            advance_inherited_candidate(setup,node,args.nodes,args.seconds_per_node,args.publish_cell_prefix,args.rounds,
                                        args.contract_geometric_budget,sextic=moment,moment_options=moment_options,
                                        interval_floor=args.interval_floor,radial_probe=args.radial_probe,
                                        sensitivity_split=args.sensitivity_split,screen=args.screen_closure_duals)
        return
    if args.phase=="physical-shells":
        require(args.mask and 0 not in args.mask and all(0<=k<=3 for k in args.count_cell or []),
                "select nonzero physical masks and up to three marked strong edges")
        physical_shell_cases(setup,args.mask,args.count_cell or [0,1,2])
        return
    if args.phase in ("shell-rank","shell-tree"):
        require(args.count_cell or args.mask,"supply shell counts or physical graph masks")
        require(all(1<=k<=9 for k in args.count_cell or []),"unexpected shell count")
        if args.publish_cell_prefix:
            publish_shell_prefix(args.count_cell[0],args.shell_topology[0])
            return
        counts=args.count_cell or (list(range(1,10)) if 0 in (args.mask or []) else [])
        graphs=[g for g in args.mask or [] if g!=0]
        if args.phase=="shell-tree":
            shell_tree_cases(setup,counts,graphs,args.nodes,args.graph_seconds,args.shell_bundle,
                             force_seconds=args.seconds_per_node if args.shell_force or args.sparse_sextic else None,shifted=args.shifted_rank,
                             topologies=args.shell_topology,profiles=args.inherited_marginals,colored=args.rank_distance_cuts,envelope=args.rank_envelope,carry=args.cell_marginals,
                             sparse_sextic=args.sparse_sextic,geometry=args.contract_geometric_budget,
                             cover=args.propagate_embedded_cover,paired=args.paired_fragment_energies,refine_sextic=args.shell_force,
                             fixed_partitions=args.geometric_budget,moment_options=moment_options)
        else:
            shell_rank_cases(setup,counts,graphs)
        return
    if args.phase=="profile-root":
        for mask in args.mask or [0]:
            profile_root(setup,mask,args.seconds_per_node)
        return
    if args.phase in ("colored-tree","force-tree"):
        require(args.mask,"partition search needs explicit masks")
        for mask in args.mask:
            if args.sparse_sextic and args.force:
                inherited_physical_tree(setup,mask,args.seconds_per_node,args.nodes,args.graph_seconds,
                                        args.propagate_embedded_cover,args.paired_fragment_energies,
                                        moment_options=moment_options,cell_rays=args.cell_rays)
                continue
            if args.publish_subtree:
                publish_partition_subtrees(mask,args.phase.split("-")[0],args.publish_subtree,
                                           projected=bool(projected),threshold=args.partition_floor)
                continue
            for subtree in args.partition_subtree or [None]:
                if stopping():
                    break
                partition_tree(setup,mask,args.phase.split("-")[0],args.seconds_per_node,args.nodes,args.graph_seconds,
                               args.partition_floor,shell_cuts=args.shell_cuts,inherit=args.inherited_marginals,
                               breadth=args.breadth_first,seed_floor=args.seed_floor,rank_cuts=args.rank_distance_cuts,source_ceiling=args.source_ceiling,subtree=subtree,cell_marginals=args.cell_marginals,geometric_budget=args.geometric_budget,
                               force_cells=(args.force and args.phase=="colored-tree") or
                                           (args.shell_force and args.phase in ("force-tree","colored-tree")),sparse_sextic=args.sparse_sextic,
                               geometry=args.contract_geometric_budget,cover=args.propagate_embedded_cover,paired=args.paired_fragment_energies,
                               moment_options=moment_options,cell_rays=args.cell_rays,projected=projected)
        return
    if args.phase == "extrema":
        for graph in (args.mask or [0]):
            extremal_contraction(setup, graph, args.rounds, args.seconds_per_node)
        return
    if args.phase == "weights":
        combine_fragments(setup)
        return
    if args.phase == "symmetric":
        if args.triangle_plane:
            triangle_plane_cover(setup,args.moment_backend,args.moment_block_size,args.axial_moments,args.exterior_lifts)
            return
        if args.long_pair_counts:
            histogram_cover(setup,args.strengthen,args.moment_backend,args.count_cell,args.refine_marginals)
            return
        for graph in (args.mask or [0]):
            if args.coarse_orbits:
                coarse_moment_root(setup,graph,args.moment_backend,args.moment_block_size)
                continue
            symmetric_root(setup, graph, args.strengthen,backend=args.moment_backend,block_size=args.moment_block_size,
                           cells=args.moment_cells,geometry_lifts=args.geometry_lifts,inductive=args.seven_moments,
                           packing=args.packing_lifts,mean=args.orbit_mean,mean_power=args.mean_power,
                           refine=args.refine_marginals,exterior=args.exterior_lifts,axial=args.axial_moments,slack=args.slack_contract,
                           force_projections=args.force_projections,seconds=args.seconds_per_node,**(projected or {}))
        return
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=context) as pool:
        if args.phase == "diameter":
            (ARCHIVES/"diameter").mkdir(exist_ok=True)
            jobs=[(i,a,b) for i,(a,b) in enumerate(diameter_intervals(instance))]
            if args.diameter_cell:
                require(set(args.diameter_cell)<=set(range(len(jobs))),"unknown diameter cell")
                jobs=[j for j in jobs if j[0] in args.diameter_cell]
            for i,value in pool.map(partial(diameter_cell,setup,args.seconds_per_node,extended=args.strengthen,
                                            backend=args.moment_backend,block_size=args.moment_block_size),jobs):
                print(f"diameter cell={i} floor={value}",flush=True)
            return
        if args.phase == "candidate-bounds":
            candidate_bounds(pool,setup,args.rounds,args.seconds_per_node)
            return
        if args.phase == "candidate-frontier":
            if not CANDIDATE.is_file():
                advance_candidate_frontier(pool,setup,args.workers,args.nodes,args.seconds_per_node,
                                           close_only=args.close_only,subtree=args.candidate_subtree,
                                           energy_first=args.candidate_energy,refine=args.candidate_lifts,inherit=args.inherited_marginals,
                                           paired=args.candidate_paired_splits,radial_probe=args.radial_probe,screen=args.screen_closure_duals)
            return
        if args.phase == "polished":
            if args.parallel_leaves:
                parallel_polished_tree(pool,instance,args.mask[0],args.workers,args.nodes,args.seconds_per_node,
                                       args.seven_moments,args.local_gram)
                return
            paths = (ARCHIVES / "root_bounds").glob("*.json.gz")
            jobs = []
            for path in paths:
                g = int(path.name.split(".")[0])
                floor = read_json(path)["floor"]
                if g != candidate and floor is not None and F(floor)<=UPPER and (not args.mask or g in args.mask):
                    jobs.append((F(floor),g))
            (ARCHIVES / "polished").mkdir(exist_ok=True)
            jobs = [g for _,g in sorted(jobs,reverse=True)]
            for g,remaining in pool.map(partial(polished_tree,instance,args.seconds_per_node,args.nodes,
                                               seven=args.seven_moments,local_gram=args.local_gram),jobs):
                print(f"graph={g} pending={remaining}",flush=True)
            return
        if args.phase == "root-bounds":
            require(TABLES.is_file() and DELETIONS.is_file() and CAPS.is_file(), "missing fragment tables")
            deleted = read_json(DELETIONS).keys() | read_json(CAPS)["exclusions"].keys()
            jobs = [m for m in masks if str(m) not in deleted
                    and (m==candidate or not has_exclusion(m))
                    and (not args.mask or m in args.mask)]
            jobs.sort(key=lambda m:(-m.bit_count(),m))
            (ARCHIVES / "root_bounds").mkdir(exist_ok=True)
            if args.curve_rounds:
                for _ in pool.map(partial(force_chain_task,instance,args.seconds_per_node,args.curve_rounds),
                                  [m for m in jobs if m!=candidate]):
                    pass
                return
            if args.curve_dual:
                for _ in pool.map(partial(curve_root,instance),jobs):
                    pass
                return
            for mask,floor in pool.map(partial(force_root_task,instance,args.seconds_per_node,area=args.area,
                                              local_gram=args.local_gram,seven=args.seven_moments,
                                              moment_support=args.moment_support),jobs):
                print(f"mask={mask} floor={floor}",flush=True)
            return
        candidate_job = None
        deletions = construct_subclusters(pool, instance, masks, candidate, args.seconds_per_node)
        if args.phase == "subclusters":
            return
        caps = {}
        if args.phase in ("caps", "all") or CAPS.exists():
            caps = construct_caps(pool, instance, masks, candidate, deletions, args.seconds_per_node, args.cap_jobs)
        if args.phase == "caps":
            return
        if args.phase == "all" and not CANDIDATE.is_file():
            localization_rigidity(construct_rigidity(setup),True)
            if not NEWTON.is_file():
                build_force_inverse()
            if not ORDERED_BOX.is_file():
                candidate_bounds(pool,setup,1,args.seconds_per_node)
            if args.workers>1:
                candidate_job=pool.submit(localize,setup,args.seconds_per_node,args.localization_nodes,True)
        excluded = deletions.keys() | caps.keys()
        pending = [mask for mask in masks if mask != candidate and str(mask) not in excluded]
        if args.mask:
            selected = set(args.mask)
            pending = [mask for mask in pending if mask in selected]
        if args.force:
            # Give the graphs with wide strong-edge support an early start in deeper passes.
            degree_order = 1 if args.fragment_support and args.nodes > 25 else -1
            pending.sort(key=lambda mask: (degree_order * mask.bit_count(), mask))
        if args.phase == "all":
            if not (ARCHIVES/"weighted_fragments.json.gz").is_file():
                combine_fragments(setup)
            (ARCHIVES/"root_bounds").mkdir(exist_ok=True)
            root_task = partial(force_root_task,instance,args.seconds_per_node,area=args.area)
            for g,floor in pool.map(root_task,[candidate,*pending]):
                if g != candidate and (floor is None or (floor!="unknown" and F(floor)>UPPER)):
                    pending.remove(g)
        pending = [g for g in pending if not has_exclusion(g)]
        final_stage = "force_branch" if args.force else "branch_and_bound"
        stages = (*STAGES[:2], *((final_stage,) * args.rounds))
        if args.phase == "all" and not args.force:
            stages = (*stages, "force_branch")
        for stage in stages:
            if not pending:
                break
            task = partial(exclusion_task, instance, stage, args.seconds_per_node, args.nodes,
                           graph_seconds=args.graph_seconds, strengthen=args.strengthen, short_cut=short_cut)
            counts = Counter()
            remaining = []
            for mask, outcome, size in pool.map(task, pending, chunksize=1):
                if stopping():
                    raise SystemExit(130)
                counts[outcome] += 1
                if outcome == "open":
                    remaining.append(mask)
                if size > 1 or sum(counts.values()) % 50 == 0:
                    print(f"{stage}: graph={mask} outcome={outcome} boxes={size} counts={dict(counts)}",
                          flush=True)
            print(f"{stage}: {dict(counts)}", flush=True)
            pending = remaining
        if args.phase == "all" and pending:
            (ARCHIVES/"polished").mkdir(exist_ok=True)
            jobs = [g for g in pending if (ARCHIVES/"root_bounds"/f"{g}.json.gz").is_file()]
            search = partial(polished_tree,instance,args.seconds_per_node,args.nodes)
            for graph,remaining in pool.map(search,jobs):
                if not remaining:
                    pending.remove(graph)
        if candidate_job is not None:
            try:
                candidate_job.result()
            finally:
                if (CHECKPOINTS/"localization"/"premises.json.gz").is_file():
                    pack_localization_prefix()
    # The worker pool has been joined. The one-process moment calculation
    # can use the serial allowance while respecting the caller's tighter cap.
    serial_limit = min(bound for bound in (limit if args.mem_limit_gib else 2600000000,soft,hard) if bound>=0)
    setrlimit(RLIMIT_AS,(serial_limit,hard))
    if args.phase=="all" and 0 in pending:
        symmetric_root(setup,0,extended=True)
        if (ARCHIVES/"0.symmetric.json.gz").is_file():
            pending.remove(0)
    if args.phase == "all" and candidate_job is None and not CANDIDATE.is_file():
        localize(setup, args.seconds_per_node, args.localization_nodes, True)
    if pending:
        raise SystemExit(f"{len(pending)} non-candidate graphs remain open; rerun to resume")
    if args.phase == "all":
        subprocess.run([sys.executable, "-B", "-S", str(HERE / "verify_morse8_rho3.py"), "--seal"],
                       check=True, env=os.environ | THREADS)


if __name__ == "__main__":
    with cached_morse_values():
        main()
