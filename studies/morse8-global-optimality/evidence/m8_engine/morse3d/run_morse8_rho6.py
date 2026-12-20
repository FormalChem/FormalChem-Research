"""Construct exact-replayable certificates for the three-dimensional Morse octamer."""

import argparse
from collections import Counter, defaultdict, deque
from collections.abc import Mapping
from concurrent.futures import ProcessPoolExecutor
from contextlib import contextmanager
from copy import copy
from dataclasses import replace
from fractions import Fraction as F
from functools import lru_cache, partial
import fcntl
import gzip
import heapq
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import comb, factorial, gcd, isqrt
from multiprocessing import get_context
import os
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CORE, getrlimit, setrlimit
import signal
import subprocess
import sys
from time import monotonic
from tempfile import TemporaryDirectory
from unittest.mock import patch
from warnings import catch_warnings, filterwarnings

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results_m8_rho6"
ARCHIVES = RESULTS / "archives"
CHECKPOINTS = RESULTS / "checkpoints"
SURVEY = HERE.parent / "recon" / "landscape_survey.json"
THREADS = dict.fromkeys(("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                         "RAYON_NUM_THREADS"), "1")
os.environ.update(THREADS)

import run_morse_base as base
from run_morse7_rho3 import (colored_support, dsdp_moments, moment_box_product, moment_code,
                             polynomial_product, principal_blocks)

from Conjectures.MorseAnd2DLJ.m8_engine.core import branch_and_bound as branch
from Conjectures.MorseAnd2DLJ.m8_engine.core import census, localization as loc, relaxation_sdp as sdp
from Conjectures.MorseAnd2DLJ.m8_engine.core.interval160 import Interval
from Conjectures.MorseAnd2DLJ.m8_engine.core.potentials import MorseSpec
from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import BoxModelSpec, CertArchiveSpec, CertNode, InstanceSpec
from Conjectures.MorseAnd2DLJ.m8_engine.core.separation import prove_separation

N, D, RHO = 8, 3, F(6)
UPPER, TAU = F("-19.3274198304"), F(1, 10)
LOWER = {4: F(-6), 5: F(-141327039, 15625000), 6: F(-2497561801, 200000000),
         7: F(-2025947453, 125000000)}
SIZES = (5, 6, 7)
POTENTIAL = MorseSpec(RHO)
RADIUS = F(1, 32)
SETUP = ARCHIVES / "setup.json.gz"
TABLES = ARCHIVES / "subclusters.json.gz"
DELETIONS = ARCHIVES / "subcluster_deletions.json.gz"
CAPS = ARCHIVES / "subcluster_caps.json.gz"
SUPPORT_SEPARATION = ARCHIVES / "support_separation.json.gz"
RIGIDITY = ARCHIVES / "rigidity.json.gz"
RIGIDITY_EXTENSION = CHECKPOINTS / "rigidity_larger.json.gz"
CANDIDATE = ARCHIVES / "localization.json.gz"
STAGES = ("root_lp", "root_sdp", "branch_and_bound", "force_branch", "symmetric", "fragment_dual", "force_moment", "star_moment", "normal_faces", "partition_moment", "symmetric_tree","marked_budget")
require = base.require
BASE_FORCE_MODEL = base.force_model
BASE_EXCLUSION_SUPPORT = base.exclusion_support
STOP = None


def request_stop(_signal, _frame):
    STOP.value = 1


def stopping():
    return STOP is not None and STOP.value


def write_json(path, value, *, level=9):
    def write(stream):
        with gzip.GzipFile(fileobj=stream, mode="wb", filename="", mtime=0,compresslevel=level) as data:
            data.write(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    base.atomic_archive(path, write)


def read_json(path):
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        return json.load(stream)


def read_colored_journal(path):
    tree = read_json(path)
    name = tree.pop("frozen_intersection",None)
    if name is not None:
        prefix = f"frozen_frontier_{tree['mask']}_"
        require(path.parent==CHECKPOINTS and Path(name).name==name and name.startswith(prefix)
                and name.endswith(".json.gz") and name[len(prefix):-8].isdigit() and "intersection_cover" not in tree,
                "invalid immutable frontier checkpoint")
        tree["intersection_cover"] = read_json(path.parent/name)
    return tree,name


def freeze_intersection(mask,cover):
    with archive_lock(CHECKPOINTS):
        revision = 1
        while True:
            path = CHECKPOINTS/f"frozen_frontier_{mask}_{revision}.json.gz"
            if not path.exists():
                write_json(path,cover,level=2)
                return path.name
            if read_json(path)==cover:
                return path.name
            revision += 1


def witness_from_survey():
    survey = json.loads(SURVEY.read_text(encoding="utf-8"))
    record = next(row for row in survey["morse_3d"] if row["n"] == N and row["rho"] == RHO)
    require(record["minimum"]["point_group"] == "Cs", "unexpected survey minimum")
    scale = 1 << 60
    points = [[str(F(round(F(value) * scale), scale)) for value in point]
              for point in record["minimum"]["coordinates_extended_precision"]]
    return base.canonical_witness(points, POTENTIAL, TAU)


def instance_from_setup(setup):
    separation = base.read_separation(setup["separation"])
    require(separation.excludes_short_weak_edges, "unproved short weak-edge exclusion")
    return InstanceSpec(D, N, "morse", RHO, UPPER, TAU,
                        separation.r_min, separation.diameter, True)


def construct_separation(tau):
    from scipy.optimize import OptimizeWarning, linprog

    def single_thread_linprog(*args, **kwargs):
        options = (kwargs.pop("options", None) or {}) | {"threads": 1}
        with catch_warnings():
            filterwarnings("ignore", message="Unrecognized options detected", category=OptimizeWarning)
            return linprog(*args, options=options, **kwargs)

    with patch("scipy.optimize.linprog", single_thread_linprog):
        return prove_separation(D, N, POTENTIAL, UPPER, LOWER, tau, force_case_seconds=30)


def prepare():
    if SETUP.exists():
        return read_json(SETUP)
    points, mask = witness_from_survey()
    energy = loc.certify_witness(points, POTENTIAL, UPPER)
    separation = construct_separation(TAU)
    require(separation.excludes_short_weak_edges, "unproved short weak-edge exclusion")
    limit = base.weak_edge_limit(N, UPPER, TAU)
    graphs = census.burnside_census(N, limit)
    survivors, deletions = census.filter_by_deletion(N, graphs, TAU, UPPER, LOWER)
    require(mask in {graph.mask for graph in survivors}, "witness graph absent from census")
    setup = {"U_8": str(UPPER), "tau": str(TAU), "candidate": mask, "witness": points,
             "witness_energy": list(map(str, energy.bounds())),
             "separation": base.separation_json(separation),
             "prior_bounds": {str(k): str(v) for k, v in LOWER.items()},
             "weak_edge_limit": limit, "census": [list(graph) for graph in graphs],
             "base_deletions": base.deletion_json(deletions)}
    write_json(SETUP, setup)
    print(f"witness candidate={mask} r_min>{separation.r_min} D_8<{separation.diameter} "
          f"census={len(graphs)}/{len(survivors)}", flush=True)
    return setup


def construct_support_separation(instance):
    if not SUPPORT_SEPARATION.exists():
        tau = F(1, 5)
        separation = construct_separation(tau)
        require(separation.r_min > instance.r_min, "support separation gives no improvement")
        write_json(SUPPORT_SEPARATION, {"tau": str(tau), "separation": base.separation_json(separation)})
        print(f"stationary support r_min>{separation.r_min} via tau={tau}", flush=True)
    return base.read_separation(read_json(SUPPORT_SEPARATION)["separation"]).r_min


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


@lru_cache(maxsize=4096)
def canonical_edge_map(size,raw,code):
    pairs = census.edges(size)
    index = {p:i for i,p in enumerate(pairs)}
    for perm in permutations(range(size)):
        if census._relabel(raw,perm,pairs,index)==code:
            return tuple(index[tuple(sorted((perm[i],perm[j])))] for i,j in pairs)
    raise ValueError("fragment labeling does not match its archive")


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


@contextmanager
def archive_lock(directory):
    descriptor = os.open(directory,os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(descriptor,fcntl.LOCK_EX)
        yield
    finally:
        os.close(descriptor)


def publish_exclusion(mask,stage,writer):
    # Independent construction passes may finish the same graph. Preserve
    # the first archive and the verifier's unique stage assignment.
    with archive_lock(ARCHIVES/"exclusion"):
        for prior in STAGES:
            if exclusion_path(mask,prior).is_file():
                return prior
        writer(exclusion_path(mask,stage))
    return stage


def publish_exclusion_json(mask,stage,record):
    return publish_exclusion(mask,stage,lambda path:write_json(path,record))


def saved_graph_floor(mask):
    path = CHECKPOINTS / f"{mask}.branch.gz"
    if not path.is_file():
        return F(-comb(N, 2))
    return min((F(item[0]) for item in read_json(path)["frontier"]), default=UPPER)


def padded_result(model, result):
    if result.certificate is None:
        return result
    cert = result.certificate
    missing = len(model.psd_cones) - len(cert["factors"])
    if missing:
        cert = {**cert, "factors": [*cert["factors"], *([[]] * missing)]}
    return replace(result, certificate=cert)


def induced_energy_rows(model,fragment_bounds):
    for size,code,edges in induced(model.instance.n,model.weak_mask,range(5,model.instance.n)):
        value = fragment_bounds[size,code]
        if value is not None and value>max(LOWER[size],-len(edges)+(1-TAU)*code.bit_count()):
            terms = {i:-a for e in edges for i,a in sdp._energy_terms(model.variables,e)}
            yield base.ExactRow(terms,-value,"induced_graph_energy")


def curved_exclusion_model(*args, fragment_bounds=None, **kwargs):
    model = BASE_FORCE_MODEL(*args, **kwargs)
    pivots = tuple((lo + hi) / 2 for lo, hi in model.box)
    rows = list(sdp.curved_force_rows(model, pivots))
    if fragment_bounds is not None:
        rows.extend(induced_energy_rows(model,fragment_bounds))
    return replace(model, inequalities=(*model.inequalities, *rows))


def fragment_exclusion_support(instance, mask, box, order, *, rank=False, prior=None,
                               short_cut=None, radon=False, fragment_bounds=None,occurrences=None):
    """Contract each edge by the sublevel budget left outside an induced fragment."""
    support = BASE_EXCLUSION_SUPPORT(instance, mask, box, order, rank=rank, prior=prior,
                                     short_cut=short_cut, radon=radon)
    if support is None or short_cut is None:
        return support
    require(fragment_bounds is not None, "strengthened support lacks proved fragment bounds")
    edges = set(range(len(box)))
    fragments = [(tuple(sorted(edges.difference(keep))), (occurrences or {}).get(keep,fragment_bounds[size, code]))
                 for size, code, keep in induced(instance.n, mask, range(5,instance.n))]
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
        updated = base.contract_geometry(instance.n, tuple(narrowed), order)
        if updated is None or updated == support:
            return updated
        support = updated
    return support


def advance_curved_exclusion(state, steps, seconds, deadline, short_cut, depth_first):
    """Process open boxes using rank and stationary force constraints."""
    support_flags = {"rank_geometry": True, "inductive_support": True, "radon_geometry": True}
    if short_cut is not None:
        support_flags["certified_r_min"] = str(short_cut)
    bounds = table_bounds()
    for _ in range(steps):
        if not state.frontier or monotonic() >= deadline or stopping():
            return
        if depth_first:
            index = max(range(len(state.frontier)), key=lambda i: state.frontier[i][1])
            item = state.frontier[index]
            state.frontier[index] = state.frontier[-1]
            state.frontier.pop()
            heapq.heapify(state.frontier)
        else:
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
            node_deadline = min(deadline, monotonic() + seconds)
            result = sdp.solve(model, seconds=max(.01, node_deadline - monotonic()), ceiling=ceiling)
            leaf = branch._leaf(node, result, options, UPPER)
            if (leaf is None and result.primal is not None and result.lower is not None
                    and result.lower >= UPPER - F(1, 4) and node_deadline - monotonic() > 1):
                pair_rows = base.propose_pair_moment_rows(model, result.primal)
                lift_rows = base.propose_morse_lift_rows(model, result.primal)
                if pair_rows or lift_rows:
                    tighter = base.with_morse_lift_rows(base.with_pair_moment_rows(model, pair_rows),
                                                       lift_rows)
                    trial = sdp.solve(tighter, seconds=max(.01, node_deadline - monotonic()))
                    if trial.certificate and (trial.certificate["farkas"] or trial.lower > result.lower):
                        options.update(pair_moment_support=pair_rows, morse_lift_support=lift_rows)
                        model, result = tighter, trial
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
                   short_cut=None, depth_first=False):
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
                    advance_curved_exclusion(state, batch, seconds, deadline, short_cut, depth_first)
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
    stage = publish_exclusion(mask,stage,lambda path:base.atomic_archive(
        path,lambda out:branch.write_exclusion_tree(state,out)))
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


@lru_cache(maxsize=8192)
def grid_energy(q):
    return POTENTIAL.energy_interval(Interval.rational(q)).bounds()[0]


def radial_floor(interval, weak):
    # Round towards the well. The Morse energy is monotone on either side.
    lo, hi = interval.bounds()
    if lo > 1:
        floor = grid_energy(F((lo*1024).__floor__(),1024))
    elif hi < 1:
        floor = grid_energy(F((hi*1024).__ceil__(),1024))
    else:
        floor = F(-1)
    return max(-TAU, floor) if weak else floor


@lru_cache(maxsize=8192)
def movement_bounds(a,b,d):
    r,s = Interval.rational(a,b).sqrt().bounds()
    r,s = F((r*4096).__floor__(),4096)-2*d,F((s*4096).__ceil__(),4096)+2*d
    require(r>0,"fragment displacement reaches a collision")
    u = POTENTIAL._u(Interval.rational(r)).bounds()[1]
    positive = min(F(1,4),u)
    force = 2*RHO*max(positive,u*max(0,u-1))
    # Largest eigenvalue of an individual pair Hessian anywhere along the move.
    hessian = max(2*RHO*positive/r,2*RHO**2*u*max(0,2*u-1))
    return r*r,s*s,F((1024*force).__ceil__(),1024),F((1024*hessian).__ceil__(),1024)


@lru_cache(maxsize=2048)
def radial_force_costs(a,b):
    vals = []
    for j in range(128):
        q = Interval.rational(a+(b-a)*F(j,128),a+(b-a)*F(j+1,128))
        u = POTENTIAL._u(q.sqrt())
        sq = (2*RHO*u*(1-u)).square().bounds()[0]
        vals.append(max(0,(sq*BUDGET_UNIT).__floor__()))
    return a,b,tuple(vals)


@lru_cache(maxsize=4096)
def gamma_cell(index):
    return POTENTIAL.gamma_interval(Interval.rational(F(index,256),F(index+1,256)))


def inverse_gamma(interval, bound):
    # The Morse force coefficient can turn within this domain. Keep every
    # grid cell whose outward enclosure meets the allowable force interval.
    low,high = interval.bounds()
    first = (low*256).__floor__()
    last = (high*256).__floor__()
    while first<=last and (gamma_cell(first).hi<bound.lo or gamma_cell(first).lo>bound.hi):
        first += 1
    while last>=first and (gamma_cell(last).hi<bound.lo or gamma_cell(last).lo>bound.hi):
        last -= 1
    if last<first:
        return None
    low,high = max(low,F(first,256)),min(high,F(last+1,256))
    return Interval.rational(low,high) if low<=high else None


def normal_force_bounds(signs, heights, anchors):
    # At a point on the anchor face, the normal component of the force from
    # the two other face vertices vanishes identically. All other vertices
    # have their common signed heights above that same face.
    z = [-v if signs>>j&1 else v for j,v in enumerate(heights)]
    tightened = {}
    for incident in anchors:
        forces = [g*h for (_,g),h in zip(incident,z,strict=True)]
        lo,hi = sum(v.lo for v in forces),sum(v.hi for v in forces)
        if lo>0 or hi<0:
            return None
        for (e,g),h,f in zip(incident,z,forces,strict=True):
            if h.lo<=0<=h.hi:
                tightened[e] = g
                continue
            allowed = -Interval(lo-f.lo,hi-f.hi)/h
            a,b = max(g.lo,allowed.lo),min(g.hi,allowed.hi)
            if a>b:
                return None
            tightened[e] = Interval(a,b)
    return tightened


@lru_cache(maxsize=4096)
def regular_strain_coefficient(endpoint):
    if endpoint==1:
        return RHO**2/4
    q = Interval.rational(endpoint)
    ratio = (1-POTENTIAL.u_interval(q))/(q-1)
    return ratio.square().bounds()[0]


def regular_simplex_height(inst,mask,edges,intervals,minima,slack,anchors):
    if any(mask>>e&1 for e in edges):
        return None
    # (1-u)/(q-1) = rho/(sqrt(q)+1) times the integral from 0 to 1
    # of exp(-rho*t*(sqrt(q)-1)). Both factors decrease with q.
    endpoint = max(intervals[e].bounds()[1] for e in edges)
    endpoint = F((endpoint*4096).__ceil__(),4096)
    coeff = regular_strain_coefficient(endpoint)
    budget = slack+sum(1+minima[e] for e in edges)
    if budget<0 or coeff<=0:
        return None
    error = Interval.rational(budget*anchors/(2*(anchors+1)*coeff)).sqrt()
    # The regular simplex has centered Gram J/2. Double centering the
    # distance errors perturbs its operator norm by at most ||dq||/sqrt(2).
    # A difference to an affine combination of k anchors has squared
    # coefficient norm >= 1+1/k; equality holds at their barycenter.
    factor = F(anchors+1,anchors)
    bounds = Interval.rational(F(1,2))-error
    lower = Interval(max(0,bounds.lo),max(0,bounds.lo))
    upper = Interval.rational(F(1,2))+error
    return Interval((lower*factor).sqrt().lo,(upper*factor).sqrt().hi)


def simplex_frame_cones(model):
    """Rank-three frame bounds from the energy spent on every strong tetrahedron."""
    n = model.instance.n
    pairs = census.edges(n)
    index = {pair:e for e,pair in enumerate(pairs)}
    intervals = [Interval.rational(*b) for b in model.box]
    minima = [radial_floor(q,model.weak_mask>>e&1) for e,q in enumerate(intervals)]
    slack = model.instance.U-sum(minima)
    W = model.variables["W"]
    lookup = sdp._lift_indices(len(pairs))
    r = n-1
    cones = []
    def add(terms,i,j,value):
        if i!=j:
            terms[index[min(i,j),max(i,j)]] += value
    for tetra in combinations(range(n),4):
        edges = [index[pair] for pair in combinations(tetra,2)]
        if any(model.weak_mask>>e&1 for e in edges):
            continue
        endpoint = max(model.box[e][1] for e in edges)
        k = regular_strain_coefficient(F((endpoint*4096).__ceil__(),4096))
        budget = slack+sum(1+minima[e] for e in edges)
        if k<=0 or budget<0:
            continue
        # For a unit centered weight vector on four vertices, sum_{i<j}
        # (w_i*w_j)^2 = (1-sum_i w_i^4)/2 <= 3/8.
        eps = Interval.rational(3*budget/(8*k)).sqrt().bounds()[1]
        alpha = F(((F(1,2)-eps)*4096).__floor__(),4096)
        beta = F(((F(1,2)+eps)*4096).__ceil__(),4096)
        if alpha<=0:
            continue
        # The nonzero eigenvalues of the centered tetrahedron Gram matrix
        # are those of the Cartesian frame operator sum_k v_k*v_k^T.
        # The positive lower bound supplies all three Cartesian directions.
        products = []
        for i in range(r):
            row = []
            for k in tetra:
                terms = defaultdict(int)
                add(terms,r,k,4)
                add(terms,i,k,-4)
                for t in tetra:
                    add(terms,i,t,1)
                    add(terms,r,t,-1)
                row.append({e:c for e,c in terms.items() if c})
            products.append(row)
        lower,upper = [],[]
        for i,j in combinations_with_replacement(range(r),2):
            quad = defaultdict(int)
            for x,y in zip(products[i],products[j],strict=True):
                for e,c in x.items():
                    for f,d in y.items():
                        quad[W[lookup[min(e,f),max(e,f)]]] += c*d
            gram = defaultdict(int)
            add(gram,i,r,1)
            add(gram,j,r,1)
            add(gram,i,j,-1)
            linear = [(model.variables["s"][e],32*c) for e,c in gram.items() if c]
            lower.append(sdp._row([*quad.items(),*((e,-alpha*c) for e,c in linear)]))
            upper.append(sdp._row([*((e,-c) for e,c in quad.items()),*((e,beta*c) for e,c in linear)]))
        cones.extend((sdp.PSDConeSpec("compression",r,tuple(lower)),sdp.PSDConeSpec("compression",r,tuple(upper))))
    return replace(model,psd_cones=(*model.psd_cones,*cones))


def face_force_rows(n, heights, signs, free, intervals):
    pairs = census.edges(n)
    pivot = max(range(len(free)),key=lambda j:heights[j].lo)
    images = []
    zero = Interval.rational(0)
    for bits in signs:
        image = [zero]*n
        for j,v in enumerate(free):
            negative = ((bits>>j)^(bits>>pivot))&1
            image[v] = -heights[j] if negative else heights[j]
        images.append(image)
    rows = [[({},F(0)),({},F(0))] for _ in range(n)]
    gammas = [POTENTIAL.gamma_interval(q).bounds() for q in intervals]
    for e,(i,j) in enumerate(pairs):
        ranges = [image[i]-image[j] for image in images]
        lo,hi = Interval(min(h.lo for h in ranges),max(h.hi for h in ranges)).bounds()
        mid,rad = (lo+hi)/2,(hi-lo)/2
        a,b = gammas[e]
        slope = (abs(b)-abs(a))/(b-a) if b>a else F(0)
        intercept = abs(a)-slope*a
        # On [a,b] the affine secant majorizes |gamma|, so the
        # signed normal product is bounded by affine functions of gamma.
        for vertex,center in ((i,mid),(j,-mid)):
            for side,exact in enumerate((center-rad*slope,-center-rad*slope)):
                terms,rhs = rows[vertex][side]
                c = F(round(exact*4096),4096)
                if c:
                    terms[e] = c
                rhs += rad*intercept+abs(c-exact)*max(abs(a),abs(b))
                rows[vertex][side] = terms,rhs
    for pair in rows:
        for terms,rhs in pair:
            rhs = F((rhs*(1<<24)).__ceil__(),1<<24)
            if sum(c*gammas[e][c>0] for e,c in terms.items())>rhs:
                yield terms,rhs


def add_face_rows(model, rows):
    columns = model.variables["gamma"]
    extra = [base.ExactRow({columns[e]:c for e,c in terms.items()},rhs,"face_normal_force")
             for terms,rhs in rows]
    return replace(model,inequalities=(*model.inequalities,*extra))


def face_equilibrium_possible(n,free,heights,signs,intervals,budget):
    zero = Interval.rational(0)
    z = [zero]*n
    for j,v in enumerate(free):
        z[v] = -heights[j] if signs>>j&1 else heights[j]
    net = [zero]*n
    virial = zero
    for (i,j),q in zip(census.edges(n),intervals,strict=True):
        h = z[i]-z[j]
        gamma = POTENTIAL.gamma_interval(q)
        force = gamma*h
        net[i] += force
        net[j] -= force
        virial += gamma*h.square()
    if not all(v.lo<=0<=v.hi for v in (*net,virial)):
        return False
    return budget is None or sum(budget_minimum(t,*q.bounds()) for t,q in
                                 zip(budget[1],intervals,strict=True))<=budget[0]*BUDGET_UNIT


def trilateration_support(inst, mask, box, order, normal_force=False, simplex=False, rows=None,
                          *,orientation=None,budget=None,oriented_equilibrium=True):
    """Intersect the two mirror placements about each three-vertex anchor face."""
    n = inst.n
    pairs = census.edges(n)
    lookup = {edge:i for i,edge in enumerate(pairs)}
    def edge(i,j):
        return lookup[min(i,j),max(i,j)]
    def intersect(x,y):
        a,b = max(x.lo,y.lo),min(x.hi,y.hi)
        return Interval(a,b) if a<=b else None
    def nonnegative_sqrt(x):
        return Interval(max(0,x.lo),x.hi).sqrt() if x.hi>=0 else None
    intervals = [Interval.rational(a,b) for a,b in box]
    faces = list(combinations(range(n),3))
    def uncertainty(face):
        return sum((box[edge(i,j)][1]-box[edge(i,j)][0])/box[edge(i,j)][0]
                   for i,j in combinations(face,2))
    faces.sort(key=uncertainty)
    if orientation is not None:
        faces.sort(key=lambda face:face!=orientation[0])
        if len(orientation)>3 and orientation[3]:
            faces.append(orientation[0])
    for a,b,c in faces:
        if simplex:
            minima = [radial_floor(q,mask>>e&1) for e,q in enumerate(intervals)]
            slack = inst.U-sum(minima)
            if slack<0:
                return None
            triangle = (edge(a,b),edge(a,c),edge(b,c))
        ab,ac,bc = (intervals[edge(i,j)] for i,j in ((a,b),(a,c),(b,c)))
        twice_ab = 2*ab.sqrt()
        x_c = (ac-bc+ab)/twice_ab
        y_c = nonnegative_sqrt(ac-x_c.square())
        if y_c is not None and orientation is not None and orientation[2] and (a,b,c)==orientation[0]:
            # The squared altitude (y+z)/2 - x/4 - (y-z)^2/(4*x)
            # is jointly concave on x>0, hence its minimum over a box
            # is attained at a corner. This also certifies noncollinearity.
            floor = min((y+z)/2-x/4-(y-z)**2/(4*x) for x,y,z in
                        product(ab.bounds(),ac.bounds(),bc.bounds()))
            low = Interval.rational(max(0,floor)).sqrt().lo
            if low>y_c.hi:
                return None
            y_c = Interval(max(y_c.lo,low),y_c.hi)
        if y_c is not None and simplex:
            cap = regular_simplex_height(inst,mask,triangle,intervals,minima,slack,2)
            if cap is not None:
                y_c = intersect(y_c,cap)
        if y_c is None:
            return None
        if y_c.lo == 0:
            continue
        free = [i for i in range(n) if i not in (a,b,c)]
        q_a = [intervals[edge(a,i)] for i in free]
        q_b = [intervals[edge(b,i)] for i in free]
        q_c = [intervals[edge(c,i)] for i in free]
        z = []
        for i in range(len(free)):
            x = (q_a[i]-q_b[i]+ab)/twice_ab
            y = (q_a[i]-q_c[i]+ac-2*x*x_c)/(2*y_c)
            height = nonnegative_sqrt(q_a[i]-x.square()-y.square())
            if height is not None and simplex:
                tetra = (*triangle,edge(a,free[i]),edge(b,free[i]),edge(c,free[i]))
                cap = regular_simplex_height(inst,mask,tetra,intervals,minima,slack,3)
                if cap is not None:
                    height = intersect(height,cap)
            if height is None:
                return None
            z.append(height)
        options = []
        for i,j in combinations(range(len(free)),2):
            e = edge(free[i],free[j])
            delta = q_a[i]-q_a[j]
            dx = (delta-q_b[i]+q_b[j])/twice_ab
            dy = (delta-q_c[i]+q_c[j]-2*dx*x_c)/(2*y_c)
            planar = dx.square()+dy.square()
            alternatives = [intersect(intervals[e],planar+h.square()) for h in (z[i]-z[j],z[i]+z[j])]
            if not any(alternatives):
                return None
            costs = [radial_floor(q,mask>>e&1) if q is not None else None for q in alternatives]
            options.append((e,i,j,alternatives,costs))
        variable_edges = {row[0] for row in options}
        fixed = sum(radial_floor(q,mask>>e&1) for e,q in enumerate(intervals) if e not in variable_edges)
        hull = {}
        force_hull = {}
        admissible = []
        anchors = []
        if normal_force:
            require(inst.is_stationary,"normal force needs a stationary cluster")
            anchors = [[(edge(u,v),POTENTIAL.gamma_interval(intervals[edge(u,v)])) for v in free]
                       for u in (a,b,c)]
        # A common reflection about the face flips all signs. Fix the last sign.
        conditioned = orientation is not None and (a,b,c)==orientation[0]
        patterns = range(1<<(len(free)-1))
        if conditioned:
            patterns = orientation[1] if isinstance(orientation[1],tuple) else (orientation[1],)
        for signs in patterns:
            candidate = []
            energy = fixed
            for e,i,j,alternatives,costs in options:
                opposite = ((signs>>i)^(signs>>j))&1
                q = alternatives[opposite]
                if q is None:
                    break
                energy += costs[opposite]
                candidate.append((e,q))
            else:
                if energy <= inst.U:
                    if conditioned and oriented_equilibrium:
                        require(inst.is_stationary,"oriented face equilibrium requires stationarity")
                        trial = list(intervals)
                        for e,q in candidate:
                            trial[e] = q
                        if not face_equilibrium_possible(n,free,z,signs,trial,budget):
                            continue
                    if anchors:
                        allowed = normal_force_bounds(signs,z,anchors)
                        if allowed is None:
                            continue
                        for e,value in allowed.items():
                            previous = force_hull.get(e,value)
                            force_hull[e] = Interval(min(value.lo,previous.lo),max(value.hi,previous.hi))
                    if rows is not None:
                        admissible.append(signs)
                    for e,q in candidate:
                        if e in hull:
                            previous = hull[e]
                            q = Interval(min(q.lo,previous.lo),max(q.hi,previous.hi))
                        hull[e] = q
        if not hull:
            return None
        if rows is not None:
            require(inst.is_stationary,"face rows require stationarity")
            rows.extend(face_force_rows(n,z,admissible,free,intervals))
        for e,q in hull.items():
            intervals[e] = q
        for e,g in force_hull.items():
            q = inverse_gamma(intervals[e],g)
            if q is None:
                return None
            intervals[e] = q
    # Intersect the outward dyadic enclosures with the original rational box.
    box = tuple((max(a,q.bounds()[0]),min(b,q.bounds()[1]))
                for (a,b),q in zip(box,intervals,strict=True))
    if any(a>b for a,b in box):
        return None
    return loc._clip_order(box,order)


def distance_reference(model, terms):
    return tuple(F(terms.get(column, 0)) / 2 for column in model.variables["s"])


def schur_frame_model(model, reference, squared_radius, points):
    """Enclose the rank-three Schur complement on a certified distance ball."""
    from run_morse7_rho3 import reference_frame
    frame = reference_frame(points)
    pairs = census.edges(N)
    def gram_coeff(u,v):
        return tuple(-(u[i]*v[j]+u[j]*v[i])/2 for i,j in pairs)
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v,strict=True))
    def inverse(matrix, rounding):
        a,b,c = matrix[0]
        _,d,e = matrix[1]
        _,_,f = matrix[2]
        minor = a*d-b*b
        det = minor*f+2*b*c*e-a*e*e-d*c*c
        if min(a,minor,det)<=0:
            return None
        adj = ((d*f-e*e,c*e-b*f,b*e-c*d),
               (c*e-b*f,a*f-c*c,b*c-a*e),
               (b*e-c*d,b*c-a*e,minor))
        # A symmetric entrywise rounding error of at most 1/(2*4096)
        # has spectral norm at most 3/(2*4096).
        return [[F(round(v*4096/det)+(2*rounding if i==j else 0),4096)
                 for j,v in enumerate(row)] for i,row in enumerate(adj)]
    # For centered G=-J D J/2, ||G-G_ref||_op <= ||D-D_ref||_F/2.
    # The squared-distance matrix counts every unordered pair twice.
    error = Interval.rational(squared_radius/2).sqrt().bounds()[1]
    axes = [tuple(F(int(i==j)-int(j==N-1)) for j in range(N)) for i in range(N-1)]
    projected = [[gram_coeff(u,v) for u in frame] for v in axes]
    cones = []
    for sign in (1,-1):
        C = [[dot(gram_coeff(u,v),reference)-sign*error*dot(u,v) for v in frame] for u in frame]
        A = inverse(C, sign)
        if A is None:
            continue
        # A lower bound on C is positive definite before use. Then the three
        # Cartesian frame vectors span R^3 and G_axes=B^T C_actual^{-1} B.
        # An upper bound alone suffices for the opposite Schur inequality.
        left = [[[sum(A[a][b]*row[b][e] for b in range(3)) for e in range(EDGE_COUNT)]
                 for a in range(3)] for row in projected]
        entries = []
        for i,j in combinations_with_replacement(range(len(axes)),2):
            terms = [(column,-sign*c) for column,c in zip(model.variables["s"],gram_coeff(axes[i],axes[j]))]
            for (e,f),k in sdp._lift_indices(EDGE_COUNT).items():
                c = sum(left[i][a][e]*projected[j][a][f] +
                        (left[i][a][f]*projected[j][a][e] if e!=f else 0) for a in range(3))
                if c:
                    terms.append((model.variables["W"][k],sign*c))
            entries.append(sdp._row(terms))
        cones.append(sdp.PSDConeSpec("compression",len(axes),tuple(entries)))
    return replace(model,psd_cones=(*model.psd_cones,*cones))


def refine_distance_model(objective, lower, *, frame=False, triangulate=False, schur=False, normal_force=False, simplex=False, projections=False):
    """Use a proved squared-distance bound to contract each edge's support."""
    model, terms, offset = objective
    require(lower < 0, "distance refinement requires a negative lower bound")
    reference = distance_reference(model, terms)
    costs = [max(lo-q, q-hi, F(0))**2 for (lo,hi),q in zip(model.box,reference,strict=True)]
    slack = -lower-sum(costs) if frame else -lower
    if slack < 0:
        return None
    radii = [Interval.rational(slack + (cost if frame else 0)).sqrt().bounds()[1] for cost in costs]
    clipped = tuple((max(lo, q-r), min(hi, q+r))
                    for (lo,hi),q,r in zip(model.box, reference, radii, strict=True))
    if any(lo > hi for lo, hi in clipped):
        return None
    support = distance_support(replace(model, box=clipped), radon=True)
    rows = [] if projections else None
    if triangulate and support is not None:
        support = trilateration_support(model.instance,model.weak_mask,support,model.order,normal_force,simplex,rows)
    if support is None:
        return None
    reduced = base.with_integrated_pair_rows(candidate_model(model, support))
    if frame:
        from run_morse7_rho3 import frame_rank_model
        # The chosen Cartesian frame only supplies rational vertex weights.
        # Positive definiteness on the entire current box is checked exactly.
        points = tuple(tuple(map(F, p)) for p in read_json(SETUP)["witness"])
        reduced = with_force_residuals(reduced)
        reduced = (schur_frame_model(reduced,reference,-lower,points) if schur else
                   frame_rank_model(reduced, points))
    if rows:
        reduced = add_face_rows(reduced,rows)
    if simplex:
        reduced = simplex_frame_cones(reduced)
    refined = sdp.distance_model(reduced, reference)
    require(refined[1:] == (terms, offset), "distance objective changed under refinement")
    return refined


@lru_cache(maxsize=1024)
def sampled_quadratics(lo,hi):
    import numpy as np
    from scipy.spatial import ConvexHull

    grid = np.linspace(float(lo),float(hi),17)
    if len(set(grid))<len(grid):
        return []
    u = np.exp(float(RHO)*(1-np.sqrt(grid)))
    energy = u*(u-2)
    data = np.column_stack((grid,grid*grid,energy))
    if np.linalg.matrix_rank(data-data[0])<3:
        return []
    rows = set()
    from scipy.spatial import QhullError
    try:
        planes = ConvexHull(data).equations
    except QhullError:
        return []
    for a,b,c,_ in planes:
        if c >= -1.e-8:
            continue
        linear,quadratic = (F(round(float(-v/c)*4096),4096) for v in (a,b))
        floor = base.pair_moment_floor(POTENTIAL,lo,hi,linear,quadratic)
        constant = F((floor*(1<<32)).__floor__(),1<<32)
        rows.add((str(constant),str(linear),str(quadratic),str(lo),str(hi)))
    return sorted(rows)


def strong_candidate_energy(objective, cuts=None, normal_force=False, simplex=False, projections=False):
    from run_morse7_rho3 import frame_rank_model
    parent,terms,offset = objective
    support = distance_support(parent,radon=True)
    rows = [] if projections else None
    if support is not None:
        support = trilateration_support(parent.instance,parent.weak_mask,support,parent.order,normal_force,simplex,rows)
    if support is None:
        return None, []
    model = base.with_integrated_pair_rows(candidate_model(parent,support))
    model = with_force_residuals(model)
    points = tuple(tuple(map(F,p)) for p in read_json(SETUP)["witness"])
    model = frame_rank_model(model,points)
    model = replace(model,psd_cones=(*model.psd_cones,area_cone(model.variables["W"])))
    if cuts is None:
        cuts = [[i,*row] for i,(a,b) in enumerate(colored_support(support))
                for row in sampled_quadratics(a,b)]
    model = base.with_pair_moment_rows(model,cuts)
    if rows:
        model = add_face_rows(model,rows)
    if simplex:
        model = simplex_frame_cones(model)
    enhanced = sdp.energy_model(model,loc._exact_q(points))
    require(enhanced[1:]==(terms,offset),"candidate energy objective changed")
    return enhanced,cuts


def child_distance_objective(objective, lower):
    model, terms, offset = objective
    reference = distance_reference(model,terms)
    costs = [max(a-q,q-b,F(0))**2 for (a,b),q in zip(model.box,reference,strict=True)]
    slack = -lower-sum(costs)
    if slack<0:
        return None
    radii = [Interval.rational(slack+c).sqrt().bounds()[1] for c in costs]
    clipped = tuple((max(a,q-r),min(b,q+r)) for (a,b),q,r in zip(model.box,reference,radii,strict=True))
    if any(a>b for a,b in clipped):
        return None
    box = distance_support(replace(model,box=clipped),radon=True)
    if box is None:
        return None
    result = sdp.distance_model(candidate_model(model,box),reference)
    require(result[1:]==(terms,offset),"inherited distance objective differs")
    return result


def extent_model(root,box,witness,cuts=None):
    ref = loc._exact_q(loc._coordinates(witness))
    obj = sdp.energy_model(candidate_model(root,box),ref)
    result,cuts = strong_candidate_energy(obj,cuts,normal_force=True,simplex=True,projections=True)
    require(result is not None,"ordered candidate support eliminates the witness")
    return result[0],cuts


@lru_cache(maxsize=12)
def verified_extent(directory,count,construction=False,audit=None):
    setup = read_json(directory/SETUP.name)
    root = candidate_root(instance_from_setup(setup),setup["candidate"],setup["witness"])
    if count==0:
        return root.box
    require(type(count) is int and count>0,"invalid ordered extent round")
    previous = verified_extent(directory,count-1,construction,audit)
    row = read_json(directory/f"candidate_extent_{count}.json.gz")
    model,_ = extent_model(root,previous,setup["witness"],row["cuts"])
    if audit is not None:
        audit(model)
    new = list(model.box)
    for e,sign,bound,receipt in row["proofs"]:
        require(type(e) is int and 0<=e<len(new) and sign in (-1,1) and not receipt["farkas"],
                "invalid candidate edge objective")
        check = sdp.certificate_bound if construction else sdp.replay_certificate
        lower = check(model,receipt,objective={model.variables["s"][e]:sign})
        value = F((4096*lower).__floor__(),4096)
        require(value==F(bound),"ordered coordinate lower bound differs")
        a,b = new[e]
        new[e] = (max(a,value),b) if sign==1 else (a,min(b,-value))
    require(all(a<=b for a,b in new) and row["box"]==[list(map(str,v)) for v in new],
            "ordered extent box differs")
    return tuple(new)


def publish_extent(count,row):
    path = ARCHIVES/f"candidate_extent_{count}.json.gz"
    with TemporaryDirectory(dir=RESULTS) as temporary:
        directory = Path(temporary)
        for source in [SETUP,*(ARCHIVES/f"candidate_extent_{i}.json.gz" for i in range(1,count))]:
            os.link(source,directory/source.name)
        staged = directory/path.name
        write_json(staged,row)
        box = verified_extent(directory,count,construction=True)
        with archive_lock(ARCHIVES):
            if path.exists():
                require(read_json(path)==row,"existing candidate extent differs")
            else:
                os.link(staged,path)
    return box


def candidate_extents(setup,rounds,seconds):
    root = candidate_root(instance_from_setup(setup),setup["candidate"],setup["witness"])
    for count in range(1,rounds+1):
        if stopping():
            return
        path = ARCHIVES/f"candidate_extent_{count}.json.gz"
        if path.exists():
            verified_extent(ARCHIVES,count,construction=True)
            continue
        previous = verified_extent(ARCHIVES,count-1,construction=True)
        model,cuts = extent_model(root,previous,setup["witness"])
        new = list(model.box)
        proofs = []
        for e in sorted(range(len(previous)),key=lambda i:(not(root.weak_mask>>i&1),i)):
            for sign in (-1,1):
                if stopping():
                    return
                result = sdp.solve(model,objective={model.variables["s"][e]:sign},seconds=seconds)
                if result.lower is None or result.certificate is None:
                    continue
                require(not result.certificate["farkas"],"candidate coordinate contradicts witness")
                value = F((4096*result.lower).__floor__(),4096)
                a,b = new[e]
                interval = (max(a,value),b) if sign==1 else (a,min(b,-value))
                if interval!=new[e]:
                    proofs.append([e,sign,str(value),result.certificate])
                    new[e] = interval
        publish_extent(count,dict(box=[list(map(str,v)) for v in new],cuts=cuts,proofs=proofs))
        print(f"ordered extent round={count} proofs={len(proofs)} sum_width={sum(float(b-a) for a,b in new):.6f}",flush=True)


def extent_objective(kind,objective,count,directory,construction=False,audit=None):
    model,terms,offset = objective
    setup = read_json(directory/SETUP.name)
    root = candidate_root(instance_from_setup(setup),setup["candidate"],setup["witness"])
    require((model.instance,model.weak_mask,model.order)==(root.instance,root.weak_mask,root.order),
            "ordered extents on a different graph representative")
    extents = verified_extent(directory,count,construction,audit)
    box = tuple((max(a,l),min(b,h)) for (a,b),(l,h) in zip(model.box,extents,strict=True))
    if any(a>b for a,b in box):
        return None
    box = base.contract_geometry(N,box,root.order)
    if box is None:
        return None
    physical = candidate_model(root,box)
    if kind=="energy":
        ref = loc._exact_q(loc._coordinates(setup["witness"]))
        narrowed = sdp.energy_model(physical,ref)
    else:
        require(kind=="distance","unsupported ordered extent objective")
        narrowed = sdp.distance_model(physical,distance_reference(model,terms))
    require(narrowed[1:]==(terms,offset),"ordered extent objective changed")
    return narrowed


@lru_cache(maxsize=12)
def replay_wider_distance(instance, mask, order, reference, encoded, audit):
    item = json.loads(encoded)
    box = tuple(tuple(map(F,b)) for b in item["box"])
    root = BoxModelSpec(instance,mask,box,{},order=order)
    obj = sdp.distance_model(candidate_model(root,box),reference)
    require("ancestor" not in item["proof"],"nested ancestor receipt")
    lower = replay_candidate_dual("distance",obj,item["proof"],audit=audit)
    require(lower is not None and lower<0 and str(lower)==item["lower"],"incorrect ancestor distance")
    return lower


def replay_candidate_dual(kind, objective, proof, *, audit=None):
    if "extent_round" in proof:
        require(set(proof)=={"extent_round","inner"} and type(proof["extent_round"]) is int
                and proof["extent_round"]>0,"invalid ordered extent proof")
        inner = extent_objective(kind,objective,proof["extent_round"],ARCHIVES,audit=audit)
        if inner is None:
            require(proof["inner"] is None,"dual on an empty ordered extent")
            return None
        return replay_candidate_dual(kind,inner,proof["inner"],audit=audit)
    if "ancestor" in proof:
        require(kind=="distance" and set(proof)=={"ancestor","inner"}, "invalid ancestor distance proof")
        model,terms,_ = objective
        source = proof["ancestor"]
        box = tuple(tuple(map(F,b)) for b in source["box"])
        require(len(box)==len(model.box) and all(a<=c<=d<=b for (a,b),(c,d) in zip(box,model.box,strict=True)),
                "ancestor does not contain child")
        lower = replay_wider_distance(model.instance,model.weak_mask,model.order,distance_reference(model,terms),
                                      json.dumps(source,sort_keys=True,separators=(",",":")),audit)
        inner = child_distance_objective(objective,lower)
        if inner is None:
            require(proof["inner"] is None,"receipt on an empty inherited box")
            return None
        return replay_candidate_dual(kind,inner,proof["inner"],audit=audit)
    if "frame_energy" in proof:
        require(kind=="energy" and set(proof)<={"frame_energy","cuts","normal_force","simplex","projections"},"invalid frame energy objective")
        model,_ = strong_candidate_energy(objective,proof["cuts"],proof.get("normal_force") is True,
                                         proof.get("simplex") is True,proof.get("projections") is True)
        if model is None:
            require(proof["frame_energy"] is None, "receipt on empty candidate box")
            return None
        if audit is not None:
            audit(model[0])
        return loc.replay_sdp_objective(kind,model,proof["frame_energy"])
    if "refinements" in proof:
        require(kind == "distance" and set(proof) <= {"initial", "refinements", "frame", "trilateration", "schur", "normal_force", "simplex", "projections"}
                and bool(proof["refinements"]), "invalid iterative distance receipt")
        lower = base.check_candidate_dual(kind, objective, proof["initial"], LOWER[7],
                                          replay=True, audit=audit, lower=LOWER)
        for i, receipt in enumerate(proof["refinements"]):
            require(lower is not None and lower < 0, "distance refinement follows a closed box")
            objective = refine_distance_model(objective, lower, frame=proof.get("frame") is True,
                                              triangulate=proof.get("trilateration") is True,
                                              schur=proof.get("schur") is True, normal_force=proof.get("normal_force") is True,
                                              simplex=proof.get("simplex") is True, projections=proof.get("projections") is True)
            if objective is None:
                require(receipt is None and i == len(proof["refinements"]) - 1,
                        "empty distance refinement must end the receipt")
                return None
            require(receipt is not None, "distance refinement lacks an exact dual")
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
    _, rigidity = loc.certify_rigidity_ball(krawczyk, POTENTIAL, radius=RADIUS)
    write_json(RIGIDITY, rigidity)
    print(f"rigidity R_max={rigidity['R_max']} slices={rigidity['slices']} "
          f"Krawczyk contraction={float(F(krawczyk['contraction_inf'])):.6g}", flush=True)
    return rigidity


def localization_rigidity(baseline, strengthen):
    if RIGIDITY_EXTENSION.exists():
        return read_json(RIGIDITY_EXTENSION)
    if not strengthen:
        return baseline
    try:
        _, rigidity = loc.certify_rigidity_ball(baseline["krawczyk"], POTENTIAL,
                                                radius=F(11, 256), theta_scale=F(3))
    except ValueError:
        return baseline
    write_json(RIGIDITY_EXTENSION, rigidity)
    return rigidity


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
    ancestry = {}
    updated_receipts = {}
    next_id = 1
    closures = Counter()
    while pending:
        if stopping():
            raise SystemExit(130)
        node_id, inherited = pending.pop()
        ancestor = ancestry.pop(node_id,None)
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
            new_enclosure = None
            analytic = loc._analytic_leaf(root, box, POTENTIAL, refs, replay, d_max)
            preferred = None
            if analytic is not None:
                record["receipt"] = {"closure": analytic[0], "representative": analytic[1]}
            elif not closures["rigidity_ball"] and not closures["krawczyk"] and distance_lower(box) == 0:
                preferred = reference_split(box)
            if not record and preferred is None:
                for kind in objectives:
                    objective = loc._objective(root, box, refs, kind, 0, model_for_box, sdp)
                    inner = objective
                    if kind=="distance" and ancestor is not None:
                        inner = child_distance_objective(objective,F(ancestor["lower"]))
                    if inner is None:
                        proof = exact = None
                    else:
                        proof = propose(kind, inner)
                        if proof is None:
                            continue
                        exact = checked(kind, inner, proof)
                    if kind=="distance" and ancestor is not None:
                        proof = {"ancestor":ancestor,"inner":proof}
                    elif kind=="distance" and exact is not None and -1<exact<0:
                        new_enclosure = {"box":[list(map(str,b)) for b in box],"proof":proof,"lower":str(exact)}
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
                if new_enclosure is not None:
                    record["distance_enclosure"] = new_enclosure
            record["node"] = node.to_json()
            write_json(path, record)
        nodes.append(record["node"])
        if node.kind == "split":
            require(node.children == (next_id, next_id + 1), "candidate checkpoint split differs")
            bound = record.get("distance_enclosure",ancestor)
            if bound is not None:
                ancestry.update(dict.fromkeys(node.children,bound))
            child = loc._child_boxes(box, node.split_edge, node.split_value)
            pending.extend(sorted(zip(node.children, child, strict=True),
                                  key=lambda item: distance_lower(item[1]), reverse=True))
            next_id += 2
        else:
            receipt_keys.add(node.certificate)
            closures[record["receipt"]["closure"]] += 1
        if len(nodes) % 10 == 0:
            print(f"candidate nodes={len(nodes)} open={len(pending)} leaves={dict(closures)}", flush=True)
    return {"archive": CertArchiveSpec("localization", 0, len(nodes)).to_json(),
            "nodes": nodes, "receipts": CandidateReceipts(directory, receipt_keys, updated_receipts),
            "rigidity": rigidity,
            "reference_orbits_ordered": 1, "ordered_representatives": [list(refs[0].action)]}


def close_candidate_frontier(root, rigidity, model_for_box, propose, checked):
    _,refs,local = loc._root_references(root,rigidity,POTENTIAL)
    require(len(refs)==1,"ambiguous ordered candidate reference")
    directory = CHECKPOINTS/"localization"
    dmax, gmax = F(rigidity["D_max"]),loc._gram_cutoff(rigidity)
    pending = [(0,root.box,0)]
    frontier = []
    while pending:
        i,raw,depth = pending.pop()
        path = directory/f"{i}.json.gz"
        box = loc._clip_order(raw,root.order)
        if not path.exists():
            frontier.append((depth,i,box))
            continue
        node = CertNode.from_json(read_json(path)["node"])
        if node.kind=="split":
            children = loc._child_boxes(box,node.split_edge,node.split_value)
            pending.extend((j,b,depth+1) for j,b in zip(node.children,children,strict=True))
    types = {"excluded_energy":"dual","excluded_distance":"dual","excluded_farkas":"farkas",
             "order_infeasible":"order_infeasible"}
    for depth,i,box in sorted(frontier):
        if stopping():
            return
        analytic = loc._analytic_leaf(root,box,POTENTIAL,refs,local,dmax)
        receipt = {"closure":analytic[0],"representative":analytic[1]} if analytic is not None else None
        for kind in (() if receipt is not None else ("energy","distance")):
            obj = loc._objective(root,box,refs,kind,0,model_for_box,sdp)
            proof = propose(kind,obj)
            if proof is None:
                continue
            bound = checked(kind,obj,proof)
            closure = loc._objective_leaf(kind,bound,UPPER,dmax,gmax)
            if closure:
                receipt = {"closure":closure,"representative":0,"objective":kind,
                           "proof":proof,"lower":None if bound is None else str(bound)}
                break
        if receipt is not None:
            node = CertNode(i,types.get(receipt["closure"],"localized"),certificate=str(i))
            write_json(directory/f"{i}.json.gz",{"node":node.to_json(),"receipt":receipt})
        print(f"candidate frontier depth={depth} id={i} closure={receipt and receipt['closure']}",flush=True)


def localize(setup, seconds, max_nodes, strengthen=False, frame=False, triangulate=False, schur=False, normal_force=False, frontier_only=False, simplex=False, projections=False,extent_round=0):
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

    def propose_inner(kind, objective):
        nonlocal count, last_result, split_inputs
        if frame and kind == "energy":
            enhanced,cuts = strong_candidate_energy(objective,normal_force=normal_force,simplex=simplex,projections=projections)
            dual = lower = None
            if enhanced is not None:
                candidate,terms,offset = enhanced
                result = sdp.solve(candidate,objective=terms,constant=offset,ceiling=UPPER,seconds=seconds)
                dual = result.certificate
                if dual is None or (not dual["farkas"] and result.lower<=UPPER):
                    return None
                lower = None if dual["farkas"] else result.lower
            proof = {"frame_energy":dual,"cuts":cuts}
            if normal_force:
                proof["normal_force"] = True
            if simplex:
                proof["simplex"] = True
            if projections:
                proof["projections"] = True
            last_result = proof,lower
            print("candidate energy closed on the contracted frame",flush=True)
            return proof
        flags = {"sublevel_contraction": True, "inductive_rows": True, "integrated_pairs": True}
        model, terms, offset = objective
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
            for _ in range(10 if frame else 6):
                if not -F(1, 2) <= lower < -distance_cutoff or stopping():
                    break
                remaining = refine_distance_model(remaining, lower, frame=frame, triangulate=triangulate, schur=schur, normal_force=normal_force, simplex=simplex,projections=projections)
                if remaining is None:
                    refinements.append(None)
                    lower = None
                    break
                tightened = remaining[0]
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
                proof = {"initial": proof, "refinements": refinements}
                if frame:
                    proof["frame"] = True
                if triangulate:
                    proof["trilateration"] = True
                if schur:
                    proof["schur"] = True
                if normal_force:
                    proof["normal_force"] = True
                if simplex:
                    proof["simplex"] = True
                if projections:
                    proof["projections"] = True
                last_result = proof, lower
                if lower is None or lower >= -distance_cutoff:
                    print(f"candidate distance refinement closed after {len(refinements)} steps", flush=True)
        return proof

    def propose(kind,objective):
        nonlocal last_result
        if not extent_round or kind=="gram":
            return propose_inner(kind,objective)
        inner = extent_objective(kind,objective,extent_round,ARCHIVES,construction=True)
        raw = None if inner is None else propose_inner(kind,inner)
        if inner is not None and raw is None:
            return None
        proof = {"extent_round":extent_round,"inner":raw}
        last_result = proof,None if inner is None else last_result[1]
        return proof

    def checked(kind, objective, receipt):
        if last_result is not None and receipt is last_result[0]:
            return last_result[1]
        return base.check_candidate_dual(kind, objective, receipt, LOWER[7], lower=LOWER)

    def split_hint():
        return branch.k_choose_split(*split_inputs) if split_inputs is not None else None

    objectives = ("energy","distance") if frame else ("distance", "energy") if strengthen else ("distance", "energy", "gram")
    if frontier_only:
        close_candidate_frontier(root,rigidity,model_for_box,propose,checked)
        return
    tree = candidate_tree(root, rigidity, baseline, model_for_box, propose, checked, split_hint,
                          max_nodes, objectives)
    base.atomic_archive(CANDIDATE, lambda out: loc.write_localization_tree(tree, out))
    print(f"localization leaves={len(tree['receipts'])} open=0", flush=True)


@lru_cache(maxsize=32768)
def morse_radial_values(q):
    require(q.lo>0,"positive squared distance required")
    r = q.sqrt()
    return r,POTENTIAL._u(r)


@lru_cache(maxsize=512)
def morse_color_roots(level):
    return POTENTIAL.weak_edge_root_brackets(level)


@lru_cache(maxsize=32)
def marginal_grid(lo, hi, slices=1024):
    width = hi-lo
    points = []
    cells = []
    for j in range(slices+1):
        t = F(j,slices)
        q = Interval.rational(lo+width*t)
        r,u = morse_radial_values(q)
        points.append((Interval.rational(t),(u-1).square()-1,r*u*(u-1)))
        if j==slices:
            continue
        x = Interval.rational(t,F(j+1,slices))
        q = lo+width*x
        r,u = morse_radial_values(q)
        w = u.square()
        # For tau(r)=r*(w-u), tau''(q)=(h''/r+h'/r^2-h/r^3)/4.
        tau2 = (RHO**2*(4*w-u)*r.reciprocal()+RHO*(u-2*w)*r.inverse_power(2)
                -(w-u)*r.inverse_power(3))/4
        b = 2*RHO*r.inverse_power(3)*((2*RHO*r+1)*w-(RHO*r+1)*u)
        cells.append((x,b,tau2))
    return points,cells


@lru_cache(maxsize=32)
def gamma_marginal_grid(lo,hi):
    points,cells = marginal_grid(lo,hi)
    values = []
    for x,_,_ in points:
        r,u = morse_radial_values(lo+(hi-lo)*x)
        values.append(r.reciprocal()*u*(u-1))
    curvature = []
    for x,_,_ in cells:
        q = lo+(hi-lo)*x
        r,u = morse_radial_values(q)
        w = u.square()
        b = (3*r.inverse_power(5)*(w-u)-3*RHO*r.inverse_power(4)*(u-2*w)
             +RHO**2*r.inverse_power(3)*(4*w-u))/4
        curvature.append(b)
    return values,curvature


@lru_cache(maxsize=64)
def residual_square_grid(lo,hi,profile):
    points,cells = marginal_grid(lo,hi)
    g,gg = gamma_marginal_grid(lo,hi)
    def polynomial(coeffs,x):
        s = Interval.rational(0)
        for c in reversed(coeffs):
            s = s*x+c
        return s
    first = [i*c for i,c in enumerate(profile) if i]
    second = [i*c for i,c in enumerate(first) if i]
    values = [(v-polynomial(profile,x)).square() for (x,_,_),v in zip(points,g,strict=True)]
    curvature = []
    for (x,_,_),g2 in zip(cells,gg,strict=True):
        q = lo+(hi-lo)*x
        r,u = morse_radial_values(q)
        w = u.square()
        h = (w-u)/r-polynomial(profile,x)
        h1 = (hi-lo)*(RHO*(u-2*w)/q-(w-u)*r.inverse_power(3))/2-polynomial(first,x)
        h2 = (hi-lo)**2*g2-polynomial(second,x)
        curvature.append(2*(h1.square()+h*h2))
    return values,curvature


def marginal_floor(lo,hi,polynomial,multiplicity,virial,*,cell_minima=None,gamma=0,square=0,profile=(),scaled=(),slices=1024):
    def evaluate(coefficients,x):
        value = Interval.rational(0)
        for c in reversed(coefficients):
            value = value*x+c
        return value

    if slices==1024:
        points,cells = marginal_grid(lo,hi)
    else:
        require(slices in (128,256) and not gamma and not square,"unsupported radial interpolation grid")
        points,cells = marginal_grid(lo,hi,slices)
    if gamma:
        gamma_values,gamma_curvature = gamma_marginal_grid(lo,hi)
    if square:
        squares,square_curvature = residual_square_grid(lo,hi,profile)
    scaled_grids = [(w,t**4,*marginal_grid(t*t*lo,t*t*hi,slices)) for t,w in scaled if w]
    coeff = tuple(Interval.rational(c) for c in polynomial)
    second = tuple(Interval.rational(k*(k-1)*c) for k,c in enumerate(polynomial) if k>=2)
    width_squared = (hi-lo)**2
    denominator = 8*len(cells)**2
    previous = None
    minimum = None
    for j,(x,energy,tau) in enumerate(points):
        value = multiplicity*energy+virial*tau-evaluate(coeff,x)
        for w,_,samples,_cells in scaled_grids:
            value += w*samples[j][1]
        if square:
            value -= square*squares[j]
        current = (value+gamma*gamma_values[j]).lo if gamma else value.lo
        if j:
            domain,b,tau2 = cells[j-1]
            curvature = width_squared*(multiplicity*b/4+virial*tau2)-evaluate(second,domain)
            if gamma:
                curvature += width_squared*gamma*gamma_curvature[j-1]
            if square:
                curvature -= square*square_curvature[j-1]
            for w,power,_samples,slices in scaled_grids:
                curvature += width_squared*w*power*slices[j-1][1]/4
            # All three endpoints are already integer multiples of 2^-160.
            numerator = min(previous,current)*denominator-max(0,curvature.hi)
            minimum = numerator if minimum is None else min(minimum,numerator)
            if cell_minima is not None:
                cell_minima.append(F(numerator,denominator*x.unit))
        previous = current
    return F(minimum,denominator*points[0][0].unit)


def bounded_box_product(positive,negative,bounds):
    if not bounds or not any(e in bounds for e in (*positive,*negative)):
        return moment_box_product(positive,negative)
    poly = {0:1}
    for e in positive:
        lo,_ = bounds.get(e,(0,1))
        poly = polynomial_product(poly,{0:-lo,moment_code((e,)):1})
    for e in negative:
        _,hi = bounds.get(e,(0,1))
        poly = polynomial_product(poly,{0:hi,moment_code((e,)):-1})
    return poly


@lru_cache(maxsize=2048)
def virial_majorant(lo,hi,linear,quadratic,sign):
    # -min(p-sign*tau) is an upper intercept for sign*tau-p.
    value = -marginal_floor(lo,hi,(F(0),-linear,-quadratic),F(0),F(-sign))
    return F((value*(1<<30)).__ceil__(),1<<30)


@lru_cache(maxsize=2048)
def affine_gamma_envelope(lo,hi,focus):
    require(focus in (0,1),"unknown affine force profile")
    samples,_ = gamma_marginal_grid(lo,hi)
    index = len(samples)-1 if focus==0 else (len(samples)-1)//2
    center = lambda v:F(v.lo+v.hi,2*v.unit)
    slope = (center(samples[index])-center(samples[0]))*F(len(samples)-1,index)
    slope = F(round(slope*(1<<20)),1<<20)
    low = marginal_floor(lo,hi,(F(0),slope),F(0),F(0),gamma=F(1))
    high = -marginal_floor(lo,hi,(F(0),-slope),F(0),F(0),gamma=F(-1))
    return F((low*(1<<30)).__floor__(),1<<30),F((high*(1<<30)).__ceil__(),1<<30),slope


@lru_cache(maxsize=4096)
def impossible_contact_box(inst,size,code,intervals):
    box = tuple(intervals[(code>>e)&1] for e in range(comb(size,2)))
    if any(a>b for a,b in box):
        return True
    # This is a pure distance obstruction. Give the fragment a redundant
    # energy ceiling, since a fragment of a stationary cluster can have forces.
    upper = sum(POTENTIAL.energy_range(a,b)[1] for a,b in box)
    fragment = replace(inst,n=size,is_stationary=False,U=upper)
    for _ in range(2):
        old = box
        box = base.contract_geometry(size,box,())
        if box is not None:
            box = base.contract_radon(size,box,())
        if box is not None:
            box = base.contract_rank(size,box,())
        if box is not None:
            box = trilateration_support(fragment,code,box,())
        if box is None:
            return True
        if box==old:
            break
    return False


def contact_hit_count(forbidden):
    # An actual set of off-band edges intersects each forbidden pattern.
    # Certify the first one, two or three required edges by exhaustive search.
    def possible(patterns,k):
        if not patterns:
            return True
        if not k:
            return False
        bits = min(patterns,key=int.bit_count)
        while bits:
            bit = bits&-bits
            bits -= bit
            if possible([p for p in patterns if not p&bit],k-1):
                return True
        return False
    return next((k for k in range(3) if possible(forbidden,k)),3)


@lru_cache(maxsize=2048)
def spherical_majorant(lo,hi,frequency,sign=1):
    """Quartic upper envelope of the three-dimensional spherical average."""
    t = F(frequency)
    require(lo>=0 and hi>=lo and 0<t<=8 and sign in (-1,1),"invalid spherical kernel")
    center,radius = (hi+lo)/2,(hi-lo)/2
    # Integrating the degree-48 Taylor upper bound of cos(t*r*u) for
    # 0 <= u <= 1 bounds sinc(t*r). Evaluate that polynomial in the
    # Chebyshev basis on q=center+radius*y, |y|<=1, using Horner's rule.
    coeffs = []
    # The degree-46 cosine truncation bounds cosine from below. Negating
    # that polynomial gives an upper bound for a negative kernel entry.
    for k in range(24 if sign==1 else 23,-1,-1):
        nxt = [sign*(-t*t)**k/factorial(2*k+1)]+[F(0)]*len(coeffs)
        for j,c in enumerate(coeffs):
            nxt[j] += center*c
            if j:
                nxt[j-1] += radius*c/2
            nxt[j+1] += radius*c/(2 if j else 1)
        coeffs = nxt
    # T_j(2*x-1) for x in [0,1]. Every omitted T_j lies in [-1,1].
    polynomials = ((1,),(-1,2),(1,-8,8),(-1,18,-48,32),(1,-32,160,-256,128))
    out = [sum(c*p[j] for c,p in zip(coeffs,polynomials) if j<len(p)) for j in range(5)]
    out[0] += sum(map(abs,coeffs[5:]))
    return tuple(F((c*(1<<34)).__ceil__(),1<<34) for c in out)


@lru_cache(maxsize=8192)
def rank_distance_bound(n,centers,brackets,masses=()):
    """Squared distance to rank-three Euclidean pair data, in squared-distance coordinates."""
    require(5<=n<=N and len(centers)==comb(n,2) and len(brackets)==n-1-D and
            all(type(v) is int for v in (*centers,*brackets)),"invalid centered Gram rank data")
    C = [[0]*n for _ in range(n)]
    for (i,j),v in zip(census.edges(n),centers,strict=True):
        C[i][j]=C[j][i]=v
    masses = masses or (1,)*n
    require(len(masses)==n and all(type(v) is int and 1<=v<=16 for v in masses),"invalid Gram vertex multiplicities")
    mass = sum(masses)
    sums = [sum(w*c for w,c in zip(masses,row,strict=True)) for row in C]
    # Repeat vertex i with its integer multiplicity. Restrict the centered
    # Gram to vectors constant on each repeated group with weighted sum zero.
    # The omitted coordinates are identically zero for both Gram matrices.
    M = [[masses[j]*(-mass*(C[i][j]-C[i][-1])+sums[j]-sums[-1])
          for j in range(n-1)] for i in range(n-1)]
    columns = list(zip(*M))
    power,coeff,traces = M,[1],[]
    for k in range(1,n):
        traces.append(sum(power[i][i] for i in range(n-1)))
        total = sum(a*b for a,b in zip(coeff,reversed(traces),strict=True))
        require(total%k==0,"nonintegral Gram characteristic coefficient")
        coeff.append(-total//k)
        if k<n-1:
            power = [[sum(a*b for a,b in zip(row,col)) for col in columns] for row in power]
    def above(shift):
        translated = [coeff[0]]
        for a in coeff[1:]:
            translated = [translated[0],*(v+shift*u for u,v in zip(translated,translated[1:])),
                          shift*translated[-1]+a]
        signs = [v>0 for v in translated if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    ranges = []
    for i,a in enumerate(brackets):
        b = a+3
        require(above(a)>=n-1-i and above(b)<=n-2-i,"unverified centered Gram eigenvalue bracket")
        ranges.append((a,b))
    def min_square(a,b):
        return max(a,-b,0)**2
    # For centered Gram error H, squared pair error is at least
    # 2*(||H||_F^2+tr(H)^2). The physical Gram has n-1-D zero
    # eigenvalues. Minimize over the remaining D spectral differences.
    tails = sum(min_square(a,b) for a,b in ranges)
    trace = min_square(sum(a for a,b in ranges),sum(b for a,b in ranges))
    return 2*(tails+F(trace,D+1))/(2*mass*4096)**2


@lru_cache(maxsize=256)
def rank_distance_matrices(n,masses=()):
    import numpy as np
    from scipy.linalg import helmert,null_space
    if masses:
        weights = np.sqrt(masses)
        H = null_space(weights[None,:]).T*weights
    else:
        H = helmert(n)
    return np.array([-(np.outer(H[:,i],H[:,j])+np.outer(H[:,j],H[:,i]))/2 for i,j in census.edges(n)])


@lru_cache(maxsize=64)
def energy_rank_reference(n,box,stationary=True):
    """Fit one reference Gram center against the Morse energy on this distance box."""
    import numpy as np
    from scipy.optimize import minimize
    xs = np.asarray([np.linspace(float(a),float(b),97) for a,b in box])
    u = np.exp(float(RHO)*(1-np.sqrt(xs)))
    energy,tau = u*(u-2),np.sqrt(xs)*u*(u-1)
    matrix = rank_distance_matrices(n)
    def objective(z):
        c,t,h = z[:-2],z[-2],z[-1]
        lam,V = np.linalg.eigh(np.einsum("i,ijk->jk",c,matrix))
        tail,V = lam[:-D],V[:,:-D]
        distance = 2*(tail@tail+sum(tail)**2/(D+1))
        derivative = 4*np.einsum("k,ik->i",tail+sum(tail)/(D+1),np.einsum("ak,iab,bk->ik",V,matrix,V))
        delta = xs-c[:,None]
        values = energy+h*tau-t*delta**2
        idx = np.arange(len(box)),values.argmin(axis=1)
        diff = delta[idx]
        return -(t*distance+values[idx].sum()),-np.r_[t*(derivative+2*diff),distance-diff@diff,tau[idx].sum()]
    start = np.r_[np.clip(np.ones(len(box)),xs[:,0],xs[:,-1]),.55,-.2 if stationary else 0.]
    result = minimize(objective,start,jac=True,method="L-BFGS-B",bounds=[(-3,10)]*len(box)+[(0,16),(-6,6) if stationary else (0,0)],
                      options={"maxiter":100,"ftol":1.e-12})
    c = tuple(map(int,np.rint(result.x[:-2]*4096)))
    lam = np.linalg.eigvalsh(np.einsum("i,ijk->jk",c,matrix))
    brackets = tuple(int(np.floor(v*2*n))-1 for v in lam[:-D])
    try:
        rank_distance_bound(n,c,brackets)
    except ValueError:
        return None,0.,0.,float("-inf")
    return (tuple(range(n)),c,brackets),float(result.x[-2]),float(result.x[-1]),float(-result.fun)


@lru_cache(maxsize=32768)
def shell_rank_pair_floor(a,b,c,t,h):
    span = b-a
    offset = a-F(c,4096)
    weight = F(t,4096)
    poly = weight*offset**2,2*weight*offset*span,weight*span**2
    if a==b:
        q = Interval.rational(a)
        return (POTENTIAL.energy_interval(q)+F(h,4096)*POTENTIAL.virial_interval(q)).bounds()[0]-poly[0]
    return marginal_floor(a,b,poly,F(1),F(h,4096),slices=128)


def shell_rank_scalar_floor(inst,raw,receipt):
    require(inst.n==N and inst.d==D and inst.rho==RHO and inst.is_stationary,"invalid scalar rank instance")
    centers,brackets,t,h = receipt
    require(type(t) is int and t>=0 and type(h) is int,"invalid scalar rank multipliers")
    box = colored_support(raw)
    distance = rank_distance_bound(inst.n,tuple(centers),tuple(brackets))
    return F(t,4096)*distance+sum(shell_rank_pair_floor(a,b,c,t,h) for (a,b),c in zip(box,centers,strict=True))


def propose_rank_distances(n,means,variance,limit):
    import numpy as np
    from scipy.optimize import minimize
    pairs = census.edges(n)
    proposals = []
    for size in range(D+2,n+1):
        matrices = rank_distance_matrices(size)
        for vs in combinations(range(n),size):
            edges = [pairs.index(p) for p in combinations(vs,2)]
            q = means[edges]
            def gap(c):
                lam,V = np.linalg.eigh(np.einsum("i,ijk->jk",c,matrices))
                tail,V = lam[:-D],V[:,:-D]
                distance = 2*(tail@tail+sum(tail)**2/(D+1))
                derivative = 4*np.einsum("k,ik->i",tail+sum(tail)/(D+1),
                                         np.einsum("ak,iab,bk->ik",V,matrices,V))
                return np.sum((q-c)**2)-distance,2*(c-q)-derivative
            sol = minimize(gap,q,jac=True,method="L-BFGS-B",bounds=[(-12,12)]*len(edges),
                           options={"maxiter":24})
            violation = -sol.fun-sum(variance[edges])
            if violation>1.e-6:
                centers = tuple(map(int,np.rint(4096*sol.x)))
                lam = np.linalg.eigvalsh(np.einsum("i,ijk->jk",centers,matrices))
                brackets = tuple(int(np.floor(v*2*size))-1 for v in lam[:-D])
                proposals.append((violation/len(edges),(vs,centers,brackets)))
    selected = []
    for _,cut in sorted(proposals,reverse=True):
        try:
            distance = rank_distance_bound(len(cut[0]),cut[1],cut[2])
        except ValueError:
            continue
        if distance>0:
            selected.append(cut)
        if len(selected)>=limit:
            break
    return selected


def propose_weighted_rank_distances(n,means,variance,limit=5):
    """Separate rank constraints on repeated-vertex Gram matrices."""
    import numpy as np
    from scipy.optimize import minimize
    pairs = census.edges(n)
    left,right = np.array(pairs).T
    proposals = []
    for size in (1,2,3):
        for selected in combinations(range(n),size):
            masses = tuple(4 if i in selected else 1 for i in range(n))
            weights = np.array(masses)
            edges = weights[left]*weights[right]
            matrices = rank_distance_matrices(n,masses)
            lam = np.linalg.eigvalsh(np.einsum("i,ijk->jk",means,matrices))[:-D]
            gap = (2*(lam@lam+lam.sum()**2/(D+1))-edges@variance)/edges.sum()
            proposals.append((gap,masses))
    results = []
    for _,masses in sorted(proposals,reverse=True)[:limit]:
        matrices = rank_distance_matrices(n,masses)
        weights = np.array(masses)
        edges = weights[left]*weights[right]
        def objective(center):
            values,vectors = np.linalg.eigh(np.einsum("i,ijk->jk",center,matrices))
            tail,V = values[:-D],vectors[:,:-D]
            penalty = 2*(tail@tail+sum(tail)**2/(D+1))
            derivative = 4*np.einsum("k,ik->i",tail+sum(tail)/(D+1),np.einsum("ak,iab,bk->ik",V,matrices,V))
            delta = center-means
            return edges@delta**2-penalty,2*edges*delta-derivative
        opt = minimize(objective,means,jac=True,method="L-BFGS-B",bounds=[(-12,12)]*len(pairs),
                       options={"maxiter":28})
        if -opt.fun<=edges@variance+1.e-5:
            continue
        centers = tuple(map(int,np.rint(4096*opt.x)))
        lam = np.linalg.eigvalsh(np.einsum("i,ijk->jk",centers,matrices))
        brackets = tuple(int(np.floor(x*2*sum(masses)))-1 for x in lam[:-D])
        try:
            bound = rank_distance_bound(n,centers,brackets,masses)
        except ValueError:
            continue
        if bound>0:
            results.append((tuple(range(n)),centers,brackets,masses))
    return results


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


def five_obstruction_edges(n,box,limits,vertices):
    pairs = census.edges(n)
    edges = [pairs.index(p) for p in combinations(vertices,2)]
    if not excluded_five_box(tuple(limits[e] for e in edges)):
        return None
    return sum(1<<e for e in edges if not (limits[e][0]<=4096*box[e][0]<=4096*box[e][1]<=limits[e][1]))


@lru_cache(maxsize=4)
def five_edge_sets(n):
    pairs = census.edges(n)
    return tuple(tuple(pairs.index(p) for p in combinations(vertices,2)) for vertices in combinations(range(n),5))


def five_distance_extents(graph,inst,box,short_cut,receipts=None):
    """Cut off a distance interval when five specified vertices cannot realize it."""
    domains = [((4096*a).__floor__(),(4096*b).__ceil__()) for a,b in box]
    pieces = five_edge_sets(inst.n)
    saved = []
    def obstructed(edges,axis,high,cut):
        bounds = list(domains[e] for e in edges)
        if axis>=0:
            a,b = bounds[axis]
            bounds[axis] = (cut,b) if high else (a,cut)
        return excluded_five_box(tuple(bounds))
    def narrow(edges,axis,high,cut):
        e = edges[axis]
        a,b = domains[e]
        domains[e] = (a,cut) if high else (cut,b)
    if receipts is not None:
        for k,record in enumerate(receipts):
            piece,axis,high,cut = record
            require(all(type(v) is int for v in record) and 0<=piece<len(pieces) and -1<=axis<10 and high in (0,1),
                    "invalid five-point clipping record")
            edges = pieces[piece]
            if axis<0:
                require(not high and not cut and k+1==len(receipts) and obstructed(edges,axis,high,cut),
                        "unproved five-point exclusion")
                return None,receipts
            a,b = domains[edges[axis]]
            require(a<cut<b and obstructed(edges,axis,high,cut),"unproved five-point distance clipping")
            narrow(edges,axis,high,cut)
        saved = receipts
    else:
        for j,edges in enumerate(pieces):
            if obstructed(edges,-1,0,0):
                return None,[*saved,[j,-1,0,0]]
            for axis,e in enumerate(edges):
                for high in (0,1):
                    a,b = domains[e]
                    extent = b-a
                    if extent<8 or not obstructed(edges,axis,high,b if high else a):
                        continue
                    lo,hi = 0,extent
                    for _ in range(5):
                        step = (lo+hi)//2
                        if step==lo:
                            break
                        if obstructed(edges,axis,high,b-step if high else a+step):
                            lo = step
                        else:
                            hi = step
                    if lo:
                        cut = b-lo if high else a+lo
                        narrow(edges,axis,high,cut)
                        saved.append([j,axis,high,cut])
    if not saved:
        return box,saved
    out = tuple((max(l,F(a,4096)),min(h,F(b,4096))) for (l,h),(a,b) in zip(box,domains,strict=True))
    if any(a>b for a,b in out):
        return None,saved
    out = loc._clip_order(out,graph.order)
    return (None if out is None else cap_fragment_support(inst,graph.mask,out,short_cut,graph.fixed,graph.marked_face)),saved


def propose_forbidden_five(n,box,which,grid,masses,known):
    import numpy as np
    pairs = census.edges(n)
    choices,packed = {},{}
    for outside in (.015,.06,.095,.16,.25,.36):
        for bias in (.5,.1,.9):
            bands,loss = [],[]
            for q,p in zip(grid,masses,strict=True):
                prob = np.maximum(0.,p)
                cumul = np.cumsum(prob)
                lo,hi = (min(len(q)-1,np.searchsorted(cumul,cumul[-1]*v)) for v in
                         (outside*bias,1-outside*(1-bias)))
                a,b = int(np.floor(q[lo]*4096)),int(np.ceil(q[hi]*4096))
                bands.append((a,b))
                loss.append(prob[(q*4096<a)|(q*4096>b)].sum()/cumul[-1])
            limits = tuple(bands[which[e]] for e in range(len(pairs)))
            witnesses = {}
            for vs in combinations(range(n),5):
                groups = [which[pairs.index(edge)] for edge in combinations(vs,2)]
                missing = sum(loss[g] for g in groups)
                if missing>=1.6:
                    continue
                bounds = tuple(bands[g] for g in groups)
                cut = vs,bounds
                bits = five_obstruction_edges(n,box,limits,vs)
                if bits is None:
                    continue
                witnesses[vs] = bits
                if missing<.999 and cut not in known and cut not in choices:
                    choices[cut] = 1-missing
            if len(witnesses)<2:
                continue
            for size in range(6,n+1):
                for inside in combinations(range(n),size):
                    pieces = tuple(v for v in combinations(inside,5) if v in witnesses)
                    if len(pieces)<2:
                        continue
                    patterns = tuple(witnesses[v] for v in pieces)
                    union = 0
                    for bits in patterns:
                        union |= bits
                    hits = contact_hit_count(patterns)
                    violation = hits-sum(loss[which[e]] for e in range(len(pairs)) if union>>e&1)
                    signature = (pieces,limits)
                    if hits>=2 and violation>1.e-5 and signature not in known:
                        packed[signature] = (violation,hits,union)
    expanded = []
    for vs,bounds in sorted(choices,key=lambda c:-choices[c])[:24]:
        groups = [which[pairs.index(edge)] for edge in combinations(vs,2)]
        outer = [(int(np.floor(grid[g].min()*4096)),int(np.ceil(grid[g].max()*4096))) for g in groups]
        best = bounds
        lo,hi = 0,64
        while hi-lo>1:
            k = (lo+hi)//2
            candidate = tuple((a+(l-a)*k//64,b+(h-b)*k//64) for (a,b),(l,h) in zip(bounds,outer,strict=True))
            if excluded_five_box(candidate):
                lo,best = k,candidate
            else:
                hi = k
        cut = vs,best
        if cut not in known and cut not in expanded:
            expanded.append(cut)
        if len(expanded)==12:
            break
    bundles = [(key,hits,union) for key,(_,hits,union) in sorted(packed.items(),key=lambda x:-x[1][0])[:8]]
    return expanded,bundles


def distance_bin_span(a,b):
    # Closed bins on the nonnegative squared-distance axis, with an
    # unbounded final bin. Either adjacent bin can contain a grid endpoint.
    return max(0,min(39,(16*a).__ceil__()-1)),max(0,min(39,(16*b).__floor__()))


@lru_cache(maxsize=12)
def fragment_frontier_bins(leaves):
    result = []
    for box,_,floor,table in leaves:
        edges = []
        for (a,b),source in zip(box,table,strict=True):
            first,last = distance_bin_span(a,b)
            edges.append(tuple((j,budget_minimum(source,max(a,F(j,16)),min(b,F(j+1,16)) if j<39 else b))
                               for j in range(first,last+1)))
        result.append((floor,tuple(edges)))
    return tuple(result)


def fragment_histogram_floor(cap,leaves,penalties,global_floor=None):
    require(len(penalties)==40 and all(type(v) is int and v>=0 for v in penalties),"invalid fragment radial penalties")
    return cached_fragment_histogram_floor(cap,tuple(leaves),tuple(penalties),global_floor)


@lru_cache(maxsize=256)
def cached_fragment_histogram_floor(cap,leaves,penalties,global_floor):
    # At energies above the cover, adding nonnegative penalties preserves
    # the cap. Below it, every point occurs in a covered leaf after relabeling.
    # The same radial function on all fragment edges is invariant under relabeling.
    lower = cap
    for floor,edges in fragment_frontier_bins(leaves):
        value = F(floor,BUDGET_UNIT)
        for edge in edges:
            value += min(F(c,BUDGET_UNIT)+F(penalties[j],4096) for j,c in edge)
        if global_floor is not None:
            value = max(value,global_floor+F(sum(min(penalties[j] for j,_ in edge) for edge in edges),4096))
        lower = min(lower,value)
    return lower


def fit_fragment_histogram(cap,leaves,counts):
    from scipy.optimize import linprog,OptimizeWarning
    from scipy.sparse import coo_matrix
    frontier = fragment_frontier_bins(tuple(leaves))
    if not frontier:
        return (0,)*40
    rows,cols,values,rhs = [],[],[],[]
    def add(terms,b):
        for col,value in terms:
            rows.append(len(rhs))
            cols.append(col)
            values.append(value)
        rhs.append(float(b))
    variables = 41
    for floor,edges in frontier:
        add([(40,1),*((variables+k,-1) for k in range(len(edges)))],F(floor,BUDGET_UNIT))
        for edge in edges:
            for j,c in edge:
                add([(variables,1),(j,-1)],F(c,BUDGET_UNIT))
            variables+=1
    matrix = coo_matrix((values,(rows,cols)),shape=(len(rhs),variables)).tocsr()
    with catch_warnings():
        filterwarnings("ignore",message="Unrecognized options detected",category=OptimizeWarning)
        sol = linprog([*counts,-1,*([0.]*(variables-41))],A_ub=matrix,b_ub=rhs,
                      bounds=[(0,1)]*40+[(None,float(cap))]+[(None,None)]*(variables-41),method="highs",
                      options={"threads":1,"parallel":False,"time_limit":1.})
    return tuple(max(0,round(p*4096)) for p in sol.x[:40]) if sol.success else None


@lru_cache(maxsize=12)
def reference_fragment_histograms(cap,leaves,size=5):
    result = set()
    distributions = (((16,10),),((15,4),(16,4),(25,2)),((16,6),(18,2),(29,2)),((15,3),(17,5),(34,2)))
    if size==6:
        distributions = (((16,15),),((16,12),(31,3)),((15,6),(16,6),(30,3)),((16,10),(20,3),(32,2)))
    for distribution in distributions:
        counts = [1.e-6]*40
        for j,n in distribution:
            counts[j] += n
        shape = fit_fragment_histogram(cap,leaves,counts)
        if shape and any(shape):
            result.add(shape)
    return tuple(sorted(result))


@lru_cache(maxsize=4)
def projected_force_products(n):
    """Coefficients of twice the force at i dotted with x_i-x_k, up to a common constant."""
    pairs = census.edges(n)
    index = {p:e for e,p in enumerate(pairs)}
    def edge(i,j):
        return index[min(i,j),max(i,j)]
    equations = []
    for i in range(n):
        for k in range(n):
            if i==k:
                continue
            products = Counter()
            for j in range(n):
                if j==i:
                    continue
                e = edge(i,j)
                products[e,e] += 1
                products[e,edge(i,k)] += 1
                if j!=k:
                    products[e,edge(j,k)] -= 1
            equations.append(dict(products))
    return tuple(equations)


def force_transport_terms(n,box,receipt):
    weights,thresholds = receipt
    equations = projected_force_products(n)
    require(len(weights)==len(equations) and all(type(w) is int for w in weights),"invalid projected force combination")
    products = Counter()
    for w,eq in zip(weights,equations,strict=True):
        if w:
            for key,c in eq.items():
                products[key] += w*c
    diagonal,linear,hinges,ramps = Counter(),Counter(),defaultdict(Counter),defaultdict(Counter)
    used = 0
    for (e,f),c in sorted(products.items()):
        if not c:
            continue
        if e==f:
            diagonal[e] += c
            continue
        require(used<len(thresholds),"missing projected force thresholds")
        values = thresholds[used]
        used += 1
        require(len(values)==4 and all(type(v) is int for v in values),"invalid projected force thresholds")
        a,b = box[f]
        step = (b-a)/len(values)
        linear[e] += a*c
        sign = 1 if c>0 else -1
        for j,v in enumerate(values):
            v = F(v,4096)
            # For 0 <= t <= step, y*t <= v*t + step*max(0,y-v).
            # The four clipped ramps t sum exactly to q_f-a.
            hinges[e][sign,v] += abs(c)*step
            ramps[f][a+j*step,step] += abs(c)*v
    require(used==len(thresholds),"unused projected force thresholds")
    return diagonal,linear,hinges,ramps


def propose_force_transport(n,box,which,grid,masses):
    import numpy as np
    from scipy.optimize import linprog,OptimizeWarning
    from scipy.sparse import csr_matrix,eye,hstack
    equations = projected_force_products(n)
    keys = sorted({key for eq in equations for key in eq})
    matrix = np.array([[eq.get(key,0) for eq in equations] for key in keys],dtype=float)
    u = np.exp(float(RHO)*(1-np.sqrt(grid)))
    gamma = u*(u-1)/np.sqrt(grid)
    masses = np.maximum(masses,0.)
    masses /= masses.sum(axis=1)[:,None]
    means = (gamma*masses).sum(axis=1)
    tau = (grid*gamma*masses).sum(axis=1)
    bounds = {}
    def envelope(oe,of,sign):
        label = oe,of,sign
        if label in bounds:
            return bounds[label]
        f = next(e for e,o in which.items() if o==of)
        a,b = map(float,box[f])
        step = (b-a)/4
        g = sign*gamma[oe]
        order = np.argsort(g)
        cumul = np.cumsum(masses[oe,order])
        upper = a*sign*means[oe]
        thresholds = []
        for j in range(4):
            expectation = np.clip(grid[of]-(a+j*step),0,step)@masses[of]
            k = min(len(order)-1,np.searchsorted(cumul,1-expectation/step))
            v = round(4096*float(g[order[k]]))
            thresholds.append(v)
            upper += (v/4096)*expectation+step*(np.maximum(g-v/4096,0.)@masses[oe])
        bounds[label] = upper,thresholds
        return bounds[label]
    limits = [(tau[which[e]],tau[which[e]]) if e==f else
              (-envelope(which[e],which[f],-1)[0],envelope(which[e],which[f],1)[0]) for e,f in keys]
    lo,hi = np.array(limits).T
    # Minimize the support function of the product intervals over bounded
    # combinations of stationary equations. A negative value separates the marginals.
    middle,radius = (hi+lo)/2,np.maximum(0.,(hi-lo)/2)
    cross = np.flatnonzero(radius>1.e-12)
    if not len(cross):
        return None
    centered = csr_matrix(matrix[cross])
    from scipy.sparse import vstack
    identity = eye(len(cross),format="csr")
    with catch_warnings():
        filterwarnings("ignore",message="Unrecognized options detected",category=OptimizeWarning)
        result = linprog(np.r_[middle@matrix,radius[cross]],
                         A_ub=vstack((hstack((centered,-identity)),hstack((-centered,-identity)))),
                         b_ub=np.zeros(2*len(cross)),bounds=[(-1.,1.)]*len(equations)+[(0.,None)]*len(cross),
                         method="highs",options={"threads":1,"parallel":False,"time_limit":1.5})
    if not result.success or result.fun>=-1.e-5:
        return None
    weights = np.rint(64*result.x[:len(equations)]).astype(int).tolist()
    thresholds = []
    for (e,f),c in zip(keys,matrix@weights,strict=True):
        if e!=f and c:
            thresholds.append(envelope(which[e],which[f],1 if c>0 else -1)[1])
    receipt = weights,thresholds
    diagonal,linear,hinges,ramps = force_transport_terms(n,box,receipt)
    row = np.zeros_like(grid)
    for e,j in which.items():
        row[j] += diagonal[e]*grid[j]*gamma[j]+float(linear[e])*gamma[j]
        for (sign,v),c in hinges[e].items():
            row[j] += float(c)*np.maximum(sign*gamma[j]-float(v),0.)
        for (a,width),c in ramps[e].items():
            row[j] += float(c)*np.clip(grid[j]-float(a),0.,float(width))
    return (receipt,row) if (row*masses).sum() < -1.e-5 else None


@lru_cache(maxsize=4096)
def transport_gamma_ranges(a,b,count):
    step = (b-a)/count
    return tuple(POTENTIAL.gamma_interval(Interval.rational(a+i*step,a+(i+1)*step)).bounds() for i in range(count))


def transport_cell_upper(l,h,g_range,linear,hinges,ramps):
    # The gamma portion is convex. The q portion is affine between consecutive ramp endpoints.
    def gvalue(g):
        return linear*g+sum(c*max(0,s*g-v) for (s,v),c in hinges.items())
    def qvalue(q):
        return sum(c*min(width,max(0,q-a)) for (a,width),c in ramps.items())
    knots = {z for a,w in ramps for z in (a,a+w) if l<z<h}
    return max(gvalue(g) for g in g_range)+max(qvalue(q) for q in (l,h,*knots))


class ColoredMoments:
    """Orbit averages of products of squared distances, before taking expectations."""

    def __init__(self, size, mask, mixtures=None, fixed=()):
        self.fixed = tuple(fixed)
        self.fragment_bounds = None
        self.local_fragment_floors = {}
        self.partition_fragments = ()
        self.maximum_covers = {}
        self.frontier_contacts = {}
        self.five_frontiers = ()
        self.six_frontiers = ()
        self.histogram_cuts = {5:set(),6:set()}
        self.gradient_short_cut = None
        self.use_fragment_gradients = False
        self.transport_forces = False
        self.weighted_rank = False
        self.scaled_fragments = False
        self.unconditional_fragment_lower = None
        self.branch_choice = None
        self.fragment_profiles = {}
        self.prior_budget = None
        self.geometry_budget = None
        self.mean_cell = None
        self.order = ()
        self.face_sign = None
        self.marked_face = None
        self.marked_rows = ()
        self.edge_objective = None
        self.split_edges = None
        self.mixtures = mixtures
        self.n = size
        self.m = comb(size, 2)
        self.mask = mask

    @lru_cache(maxsize=16)
    def group(self):
        triangle = set()
        labels = {}
        if self.marked_face is not None:
            face,*parts = self.marked_face
            pairs = census.edges(self.n)
            triangle = {pairs.index(p) for p in combinations(face,2)}
            guests = sorted(v for part in parts for v in part)
            labels = {pairs.index((i,j)):((i in parts[0])==(j in parts[0])) for i,j in combinations(guests,2)}
        return tuple(p for p in loc._graph_actions(self.n,self.mask)
                     if all(p[e]==e for e in self.fixed) and
                     (not labels or {p[e] for e in triangle}==triangle and all(labels.get(p[e])==v for e,v in labels.items())))

    def edge_orbits(self):
        group = self.group()
        return sorted({tuple(sorted({p[i] for p in group})) for i in range(self.m)})

    def spherical_row(self,box,frequency,vertices):
        require(self.mixtures is None and len(vertices)>=2 and
                all(type(v) is int and 0<=v<self.n for v in vertices) and
                tuple(sorted(set(vertices)))==tuple(vertices),"invalid spherical subset")
        # The integral of |sum_v exp(i*t*u.x_v)|^2 over unit directions
        # is |S|+2 sum_{e in S} sinc(t*r_e). Upper envelopes preserve >=0.
        row = defaultdict(F,{0:len(vertices)})
        pairs = census.edges(self.n)
        for pair in combinations(vertices,2):
            e = pairs.index(pair)
            code = moment_code((e,))
            for k,c in enumerate(spherical_majorant(*box[e],frequency)):
                row[k*code] += 2*c
        return row

    def weighted_kernel(self,box,frequency,weights):
        require(self.mixtures is None and len(weights)==self.n and all(type(w) is int for w in weights),
                "invalid particle kernel weights")
        t = F(frequency)
        require(0<=t<=8 and (t or not sum(weights)),"invalid particle kernel frequency")
        # Nonzero frequency integrates |sum_i w_i exp(i*t*u.x_i)|^2 over S^2.
        # At zero frequency use |sum_i w_i*x_i|^2 for zero-sum weights.
        row = Counter({0:sum(w*w for w in weights) if t else 0})
        for e,(i,j) in enumerate(census.edges(self.n)):
            w = weights[i]*weights[j]
            if not w:
                continue
            k = moment_code((e,))
            a,b = box[e]
            if not t:
                row[0] -= w*a
                row[k] -= w*(b-a)
            else:
                for d,c in enumerate(spherical_majorant(a,b,t,1 if w>0 else -1)):
                    row[d*k] += 2*abs(w)*c
        return row

    def maximum_cover_rows(self,box,enhanced=False,integral=False,steps=False,overlap=False,ceiling=UPPER):
        if not self.maximum_covers:
            return ()
        orbits = self.edge_orbits()
        rows = set()
        step_rows = set()
        forbidden = defaultdict(set)
        pair_minima = ([radial_floor(Interval.rational(a,b),self.mask>>e&1) for e,(a,b) in enumerate(box)]
                       if integral else [])
        complement = (complement_fragment_floors(self.mask,box,self.fragment_bounds,self.maximum_covers,self.local_fragment_floors,self.n,
                                                  packing=overlap=="packing")
                      if overlap else {})
        for size,code,edges in induced(self.n,self.mask,SIZES):
            if (size,code) not in self.maximum_covers:
                continue
            bits = sum(((self.mask>>e)&1)<<j for j,e in enumerate(edges))
            labels = canonical_edge_map(size,bits,code)
            counts = tuple(len(set(group).intersection(edges)) for group in orbits)
            outside = sum(v for e,v in enumerate(pair_minima) if e not in edges)
            outside = max(outside,complement.get(edges,outside))
            covers = self.maximum_covers[size,code]
            baseline = LOWER[size]
            if enhanced:
                if self.fragment_bounds is not None and self.fragment_bounds[size,code] is not None:
                    baseline = max(baseline,self.fragment_bounds[size,code])
                baseline = max(baseline,self.local_fragment_floors.get(edges,baseline),
                               *(min([cap,*(v for v in floors if v is not None)]) for _,_,floors,cap in covers))
            for orbit,cuts,floors,cap in covers:
                marked = {e for k,e in zip(labels,edges,strict=True) if k in orbit}
                global_floor = min([cap,*(v for v in floors if v is not None)])
                if enhanced:
                    global_floor = max(global_floor,baseline)
                low = max(box[e][0] for e in marked)
                below = cap
                candidates = {}
                for b,value in zip(cuts[1:-1],floors[:-1],strict=True):
                    if value is not None and (not enhanced or b>=low):
                        below = min(below,value)
                    if below>global_floor and all(box[e][0]<=b for e in marked):
                        candidates[below] = b
                for floor,b in candidates.items():
                    # A marked edge beyond b pays the entire difference
                    # between the conditional and global bounds.
                    costs = tuple(sum(e in marked and box[e][1]>b for e in group) for group in orbits)
                    rows.add((counts,costs,b,floor,floor-global_floor))
                    if integral and floor+outside>ceiling:
                        forbidden[b].add(sum(1<<e for e in marked if box[e][1]>b))
                if steps and len(candidates)>1:
                    levels = sorted((b,floor) for floor,b in candidates.items())
                    channels = []
                    for j,(b,level) in enumerate(levels):
                        following = levels[j+1][1] if j+1<len(levels) else global_floor
                        costs = tuple(sum(e in marked and box[e][1]>b for e in group) for group in orbits)
                        channels.append((costs,b,level-following))
                    # For a physical maximum, crossing successive thresholds
                    # telescopes exactly to its bin floor. The edge indicators
                    # majorize each corresponding indicator of that maximum.
                    for j in {0,len(levels)//2}:
                        if len(channels)-j>1:
                            step_rows.add((counts,tuple(channels[j:]),levels[j][1]))
        if steps:
            return tuple(sorted(step_rows))
        for cut,patterns in forbidden.items():
            bounds = dict.fromkeys(patterns,1)
            if patterns and 0 not in patterns:
                for vs in (*combinations(range(self.n),self.n-1),tuple(range(self.n))):
                    region = sum(1<<e for e,(i,j) in enumerate(census.edges(self.n)) if i in vs and j in vs)
                    subset = [bits for bits in patterns if bits&region==bits]
                    hits = contact_hit_count(subset)
                    if hits>=2:
                        union = 0
                        for bits in subset:
                            union |= bits
                        bounds[union] = max(bounds.get(union,0),hits)
            for bits,hits in bounds.items():
                costs = tuple(sum(bits>>e&1 for e in group) for group in orbits)
                rows.add(((0,)*len(orbits),costs,cut,F(hits),F(1)))
        return tuple(sorted(rows))

    @lru_cache(maxsize=16)
    def fragment_gradient_rows(self,inst,box):
        require(self.n==N and inst.is_stationary and inst.U==UPPER and self.gradient_short_cut is not None and
                self.mixtures is None,"fragment force bound requires the stationary octamer")
        pairs = census.edges(N)
        orbits = self.edge_orbits()
        outer = symmetric_support(inst,self.mask,self.gradient_short_cut)
        result = set()
        for d in (F(1,128),F(1,32)):
            moved = [movement_bounds(a,b,d) for a,b in box]
            forces = [movement_bounds(a,b,0)[2] for a,b in box]
            stable = []
            for e,((a,b,_,_),(lo,hi)) in enumerate(zip(moved,outer,strict=True)):
                if self.mask>>e&1:
                    same = radial_floor(Interval.rational(a,b),False)>-TAU
                else:
                    same = max(upper_grid_energy(a),upper_grid_energy(b))< -TAU
                stable.append(same and lo<=a<=b<=hi)
            for size,code,edges in induced(N,self.mask,(N-1,)):
                vertices = sorted({v for e in edges for v in pairs[e]})
                omitted, = set(range(N))-set(vertices)
                counts = tuple(len(set(o).intersection(edges)) for o in orbits)
                for colored in (False,True):
                    eligible = {i for i in vertices if not colored or all(stable[e] for e in edges if i in pairs[e])}
                    if not eligible:
                        continue
                    lower = LOWER[size]
                    if colored and self.fragment_bounds is not None and self.fragment_bounds[size,code] is not None:
                        lower = max(lower,self.fragment_bounds[size,code])
                    coeff = {}
                    for i in eligible:
                        pin = pairs.index(tuple(sorted((i,omitted))))
                        curvature = sum(moved[e][3] for e in edges if i in pairs[e])
                        step = min(d/max(forces[pin],F(1,1<<20)),1/(2*curvature))
                        coeff[pin] = F((step*(1<<19)).__floor__(),1<<20)
                    # For S=V\{k}, stationarity gives grad_i E_S=-grad_i V_ik.
                    # Move each eligible i by step_i*grad_i V_ik. Pair Taylor
                    # errors are at most sum_i H_i |move_i|^2, where H_i is
                    # the sum of incident upper Hessian bounds. Thus the energy
                    # decreases by at least (step_i/2)|grad_i V_ik|^2 per vertex.
                    weights = tuple(sum((coeff.get(e,0) for e in o),F(0)) for o in orbits)
                    result.add((counts,lower,weights))
        return tuple(sorted(result))

    def rank_distance_polynomial(self,box,cut):
        vs,centers,brackets,*extra = cut
        require(self.mixtures is None and tuple(vs)==tuple(sorted(set(vs))) and
                all(type(i) is int and 0<=i<self.n for i in vs) and len(extra)<=1,"invalid rank-distance subset")
        masses = tuple(extra[0]) if extra else (1,)*len(vs)
        poly = Counter({0:-rank_distance_bound(len(vs),tuple(centers),tuple(brackets),masses)})
        pairs = census.edges(self.n)
        for p,(w,v),c in zip(combinations(vs,2),combinations(masses,2),centers,strict=True):
            e = pairs.index(p)
            a,b = box[e]
            off,span = a-F(c,4096),b-a
            k = moment_code((e,))
            poly[0] += w*v*off*off
            poly[k] += w*v*2*off*span
            poly[2*k] += w*v*span*span
        return {k:v for k,v in poly.items() if v}

    def centered_rank_polynomial(self,box,cut,pivot=None):
        """Retain the physical trace and diagonal terms of the centered Gram error."""
        vs,centers,brackets = cut
        n = len(vs)
        # This checks the eigenvalue intervals and the subset/edge indexing.
        poly = Counter(self.rank_distance_polynomial(box,cut))
        poly[0] += rank_distance_bound(n,tuple(centers),tuple(brackets))
        scale = 2*n*4096
        ranges = [(F(a,scale),F(a+3,scale)) for a in brackets]
        tail = sum(max(a,-b,0)**2 for a,b in ranges)
        s0,s1 = sum(a for a,b in ranges),sum(b for a,b in ranges)
        mid,err = (s0+s1)/2,(s1-s0)/2
        rows = {i:Counter() for i in vs}
        total = Counter()
        if pivot is not None:
            require(len(pivot)==len(centers) and all(type(v) is int for v in pivot),"invalid Gram tangent point")
        star = Counter()
        star_sum = F(0)
        lo_trace = hi_trace = F(0)
        pairs = census.edges(self.n)
        for k,((i,j),c) in enumerate(zip(combinations(vs,2),centers,strict=True)):
            e = pairs.index((i,j))
            a,b = box[e]
            center = F(c,4096)
            delta = {0:center-a,moment_code((e,)):a-b}
            for out in (rows[i],rows[j],total):
                out.update(delta)
            if pivot is not None:
                value = center-F(pivot[k],4096)
                star[i] += value
                star[j] += value
                star_sum += value
            lo_trace += (center-b)/n
            hi_trace += (center-a)/n
        trace = {k:v/n for k,v in total.items()}
        # H = B_reference - B_physical. Pair error equals
        # 2||H||_F^2 + n*sum H_ii^2 + tr(H)^2. The top D spectral
        # differences sum to tr(H) minus the reference tail sum.
        def subtract_squared(p,weight,at):
            if pivot is None:
                square = polynomial_product(p,p)
            else:
                # z^2 >= 2*z0*z-z0^2, leaving a separable rank inequality.
                square = Counter({k:2*at*v for k,v in p.items()})
                square[0] -= at**2
            for k,c in square.items():
                poly[k] -= weight*c
        for i,values in rows.items():
            diag = {k:(values[k]-v/n)/n for k,v in total.items()}
            subtract_squared(diag,n,(star[i]-star_sum/n)/n)
        subtract_squared(trace,1,star_sum/n)
        trace[0] -= mid
        subtract_squared(trace,F(2,D),star_sum/n-mid)
        poly[0] += -2*tail+F(4,D)*err*max(abs(lo_trace-mid),abs(hi_trace-mid))
        return {k:v for k,v in poly.items() if v}

    def radial_rank_envelope(self,inst,support,seconds,bands=None,*,fine=False,seeds=(),cap_premise=False):
        """Fit a separable energy/virial dual with centered-Gram distance cuts."""
        import numpy as np
        from scipy.optimize import linprog,OptimizeWarning
        from scipy.sparse import csr_matrix,vstack
        require((inst.is_stationary or cap_premise and self.n<N) and self.mixtures is None,"rank envelope requires a physical graph")
        if not fine:
            self.branch_choice = None
        box = colored_support(support)
        orbits = self.edge_orbits()
        which = {e:j for j,o in enumerate(orbits) for e in o}
        count = np.array(list(map(len,orbits)))
        grid_size = 257 if fine else 97
        coordinates = np.linspace(0,1,grid_size)
        samples,units = [],[]
        for o in orbits:
            a,b = map(float,box[o[0]])
            q = a+(b-a)*coordinates
            if bands is not None:
                regions = np.asarray([(float(l),float(h)) for l,h in bands[o[0]]])
                cumulative = np.r_[0.,np.cumsum(regions[:,1]-regions[:,0])]
                if cumulative[-1]>0:
                    positions = coordinates*cumulative[-1]
                    indices = np.searchsorted(cumulative[1:-1],positions,side="right")
                    q = regions[indices,0]+positions-cumulative[indices]
                else:
                    q = np.resize(regions[:,0],grid_size)
            samples.append(q)
            units.append((q-a)/(b-a))
        grid,unit = np.asarray(samples),np.asarray(units)
        conservative = self.scaled_fragments or self.weighted_rank or self.transport_forces
        radial_slices = 256 if conservative else 128
        physical_lo = np.array([float(box[o[0]][0]) for o in orbits])[:,None]
        physical_hi = np.array([float(box[o[0]][1]) for o in orbits])[:,None]
        step_width = (physical_hi-physical_lo)/radial_slices
        lower_cell = np.clip(np.ceil(unit*radial_slices-1.e-9)-1,0,radial_slices-1)
        upper_cell = np.clip(np.floor(unit*radial_slices+1.e-9),0,radial_slices-1)
        cell_lo = physical_lo+lower_cell*step_width if conservative else grid
        cell_hi = physical_lo+(upper_cell+1)*step_width if conservative else grid
        def sampled_cost(j,source):
            a,b,values = source
            bins = len(values)/float(b-a)
            if not conservative:
                ix = np.clip(((grid[j]-float(a))*bins).astype(int),0,len(values)-1)
                return np.asarray(values)[ix]/BUDGET_UNIT
            l = np.clip(np.ceil((cell_lo[j]-float(a))*bins-1.e-8).astype(int)-1,0,len(values)-1)
            h = np.clip(np.floor((cell_hi[j]-float(a))*bins+1.e-8).astype(int),0,len(values)-1)
            costs = np.array([min(values[i:k+1]) for i,k in zip(l,h,strict=True)],dtype=float)/BUDGET_UNIT
            return np.where((cell_lo[j]<float(a)-1.e-12)|(cell_hi[j]>float(b)+1.e-12),0.,costs)
        u = np.exp(float(inst.rho)*(1-np.sqrt(grid)))
        energy,tau = u*(u-2),np.sqrt(grid)*u*(u-1)
        histogram_sources = [(size,frontiers,self.fragment_histogram_counts(size)) for size,frontiers in
                             ((5,self.five_frontiers),(6,self.six_frontiers)) if self.weighted_rank and frontiers]
        bin_lo = np.clip(np.ceil(16*cell_lo-1.e-9).astype(int)-1,0,39)
        bin_hi = np.clip(np.floor(16*cell_hi+1.e-9).astype(int),0,39)
        def sparse(arr,last):
            return csr_matrix(np.r_[arr.ravel(),last][None,:])
        equalities = [sparse(np.broadcast_to((np.arange(len(orbits))==j)[:,None],grid.shape),0)
                      for j in range(len(orbits))]
        eq_rhs = np.ones(len(orbits))
        if inst.is_stationary:
            equalities.append(sparse(count[:,None]*tau,0))
            eq_rhs = np.r_[eq_rhs,0]
        objective = np.r_[(count[:,None]*energy).ravel(),4096.]
        rows,rhs,labels = [],[],[]
        def add(row,b,label):
            # Marked fragment orbits may have rational multiplicities.
            # Only the numerical proposal uses this floating-point array.
            row = np.asarray(row,dtype=float)
            norm = max(1.,float(np.max(np.abs(row))),abs(float(b)))
            rows.append(sparse(row/norm,-1.))
            rhs.append(float(b)/norm)
            labels.append((label,norm))
        subsets = self.colored_subsets()
        for j,(counts,lower) in enumerate(subsets):
            add(-np.array(counts)[:,None]*energy,-lower,("subset",j))
        if self.scaled_fragments:
            for scale_factor in (F(15,16),F(31,32),F(63,64),F(65,64),F(33,32),F(17,16)):
                curve = np.exp(float(RHO)*(1-float(scale_factor)*np.sqrt(grid)))
                curve *= curve-2
                good,scaled_rows = self.scaled_fragment_rows(inst,scale_factor)
                outside = np.array([(cell_lo[j]<float(good[self.mask>>o[0]&1][0]))|
                                    (cell_hi[j]>float(good[self.mask>>o[0]&1][1])) for j,o in enumerate(orbits)])
                for j,(counts,lower,loss) in enumerate(scaled_rows):
                    add(-np.array(counts)[:,None]*(curve+float(loss)*outside),-lower,("scaled_fragment",(str(scale_factor),j)))
        profiles = self.induced_profiles(box) if self.fragment_profiles else ()
        codes = {k*moment_code((e,)):(which[e],k) for e in range(self.m) for k in range(1,5)}
        for j,(poly,weights) in enumerate(profiles):
            row = np.zeros_like(grid)
            for code,c in poly.items():
                if code:
                    group,power = codes[code]
                    row[group] += float(c)*unit[group]**power
            for e,w in weights.items():
                row[which[e]] -= float(w)*energy[which[e]]
            add(row,-poly.get(0,F(0)),("profile",j))
        contacts = self.stretch_rows(inst,box) if inst.is_stationary and self.n==N else ()
        for j,(near,counts,hits) in enumerate(contacts):
            row = np.zeros_like(grid)
            for k,o in enumerate(orbits):
                a,b = near[self.mask>>o[0]&1]
                row[k] = -counts[k]*((cell_lo[k]<float(a))|(cell_hi[k]>float(b)))
            add(row,-hits,("contact",j))
        cover_rows = self.maximum_cover_rows(box,enhanced=True,integral=True,overlap="packing",ceiling=inst.U)
        for j,(counts,costs,cut,floor,drop) in enumerate(cover_rows):
            row = -np.array(counts)[:,None]*energy-np.array(costs)[:,None]*float(drop)*(cell_hi>float(cut))
            add(row,-floor,("fragment_cover",j))
        for j,(counts,channels,floor) in enumerate(self.maximum_cover_rows(box,enhanced=True,steps=True)):
            row = -np.array(counts)[:,None]*energy
            for costs,cut,drop in channels:
                row -= np.array(costs)[:,None]*float(drop)*(cell_hi>float(cut))
            add(row,-floor,("fragment_steps",j))
        if self.frontier_contacts:
            for j,(counts,hits,cut,above,floor,loss) in enumerate(self.frontier_count_rows(inst,box)):
                indicator = cell_hi>float(cut) if above else cell_lo<float(cut)
                row = -np.array(counts)[:,None]*energy-float(loss)*np.array(hits)[:,None]*indicator
                add(row,-floor,("frontier_count",j))
        if self.use_fragment_gradients:
            gradient = (2*float(RHO)*u*(1-u))**2
            if conservative:
                gradient = np.array([sampled_cost(k,radial_force_costs(*box[o[0]])) for k,o in enumerate(orbits)])
            for j,(counts,floor,weights) in enumerate(self.fragment_gradient_rows(inst,box)):
                row = -np.array(counts)[:,None]*energy+np.array(weights,dtype=float)[:,None]*gradient
                add(row,-floor,("fragment_gradient",j))
        if self.prior_budget is not None:
            slack,table = self.prior_budget
            row = np.zeros_like(grid)
            for k,o in enumerate(orbits):
                row[k] = len(o)*sampled_cost(k,table[o[0]])
            add(row,slack,("budget",None))
        geometries = () if self.geometry_budget is None else (self.geometry_budget,*self.geometry_budget.get("ancestors",()))
        for index,data in enumerate(geometries):
            if "energy_floor" not in data:
                continue
            row = -count[:,None]*energy
            for k,o in enumerate(orbits):
                row[k] += len(o)*sampled_cost(k,data["table"][o[0]])
            add(row,-data["energy_floor"],("energy_budget",index))
            for kind in (("separated","separated_radial") if data.get("scalar_tangents") else ("separated",)):
                intercept,table = self.separated_energy_budget(box,index,kind)
                row = -count[:,None]*energy
                for k,o in enumerate(orbits):
                    row[k] += len(o)*sampled_cost(k,table[o[0]])
                add(row,-intercept,("separated_budget",(index,kind)))
        for e,f in self.order:
            row = np.zeros_like(grid)
            row[which[e]] -= grid[which[e]]
            row[which[f]] += grid[which[f]]
            add(row,0,("order",(e,f)))
        seen = set()
        pairs = census.edges(self.n)
        frequencies = ("0","3","4","9/2","5","11/2")
        def spectral_rows(masses,means,exponents):
            from scipy.linalg import helmert
            proposals = []
            for frequency in frequencies:
                t = float(F(frequency))
                values = ((np.sinc(t*np.sqrt(grid)/np.pi)*masses).sum(axis=1) if t else -means/2)
                matrix = np.eye(self.n) if t else np.zeros((self.n,self.n))
                for e,(i,j) in enumerate(pairs):
                    matrix[i,j] = matrix[j,i] = values[which[e]]
                basis = np.eye(self.n) if t else helmert(self.n)
                eigen,vectors = np.linalg.eigh(basis@matrix@basis.T)
                for index in np.flatnonzero(eigen < -1.e-5)[:2]:
                    v = basis.T@vectors[:,index]
                    weights = np.rint(128*v/np.max(np.abs(v))).astype(int).tolist()
                    if not t:
                        weights[-1] = -sum(weights[:-1])
                    key = (frequency,tuple(weights))
                    if ("kernel",key) in seen:
                        continue
                    poly = self.weighted_kernel(box,*key)
                    expectation = float(poly.get(0,0))+sum(float(c)*exponents[codes[k][1]][codes[k][0]]
                                                        for k,c in poly.items() if k)
                    if expectation < -1.e-6:
                        proposals.append((-expectation/sum(w*w for w in weights),key,poly))
            for _,key,poly in sorted(proposals,key=lambda item:-item[0])[:6]:
                row = np.zeros_like(grid)
                for code,c in poly.items():
                    if code:
                        j,k = codes[code]
                        row[j] -= float(c)*unit[j]**k
                add(row,poly.get(0,0),("kernel",key))
                seen.add(("kernel",key))
        def add_cuts(cuts):
            for cut in cuts:
                if cut in seen:
                    continue
                vs,centers,brackets,*extra = cut
                masses = extra[0] if extra else (1,)*len(vs)
                row = np.zeros_like(grid)
                for p,(w,v),c in zip(combinations(vs,2),combinations(masses,2),centers,strict=True):
                    k = which[pairs.index(p)]
                    row[k] -= w*v*(grid[k]-c/4096)**2
                add(row,-rank_distance_bound(len(vs),centers,brackets,masses),("weighted_rank" if extra else "rank",cut))
                seen.add(cut)
        def add_tangent(cut,pivot):
            key = ("tangent",cut,pivot)
            if key in seen:
                return
            poly = self.centered_rank_polynomial(box,cut,pivot)
            row = np.zeros_like(grid)
            for code,c in poly.items():
                if code:
                    group,power = codes[code]
                    row[group] -= float(c)*unit[group]**power
            add(row,poly.get(0,0),("tangent",(cut,pivot)))
            seen.add(key)
        center,t,h,estimate = energy_rank_reference(self.n,box,inst.is_stationary)
        scale = 1<<40
        add_cuts(seeds)
        if center is not None:
            add_cuts((center,))
            if estimate>float(inst.U)-.01 and t>0:
                factor = isqrt(round(t*scale)*scale)
                poly = self.rank_distance_polynomial(box,center)
                coefficients = Counter()
                for code,c in poly.items():
                    if code:
                        coefficients[codes[code]] += F(factor**2,scale)*c
                direct = dict(mask=self.mask,scale=scale,degree=4,rank=[],box=[],virial=round(h*scale),
                              squares=[dict(kind="rank_distance_local",cut=center,basis=[[[0,1]]],factors=[[factor]])],
                              marginals=[[round(coefficients[j,k]) for k in range(5)] for j in range(len(orbits))],
                              radial_slices=128)
                checked = self.colored_floor(inst,support,direct,bands=bands,cap_premise=cap_premise)
                if checked>inst.U:
                    print(f"single rank reference {self.mask} exact_floor={float(checked):.9f}",flush=True)
                    return direct,checked
        best = first_proof = None
        numeric = -float("inf")
        last_checked = -float("inf")
        deadline = monotonic()+seconds
        rounds = 5 if fine else 10
        for step in range(rounds):
            with catch_warnings():
                filterwarnings("ignore",message="Unrecognized options detected",category=OptimizeWarning)
                sol = linprog(objective,A_ub=vstack(rows),b_ub=rhs,A_eq=vstack(equalities),b_eq=eq_rhs,
                              bounds=(0,None),method="highs",options={"threads":1,"parallel":False,
                              "time_limit":max(.1,deadline-monotonic())})
            if not sol.success:
                break
            if sol.fun>numeric:
                record = dict(mask=self.mask,scale=scale,degree=4,box=[],rank=[],squares=[],
                              subsets=[0]*len(subsets),virial=round(-sol.eqlin.marginals[-1]*scale) if inst.is_stationary else 0,radial_slices=radial_slices)
                effective = Counter()
                for ((kind,key),norm),z in zip(labels,sol.ineqlin.marginals,strict=True):
                    w = round(max(0.,-z/norm)*scale)
                    if not w:
                        continue
                    if kind=="subset":
                        record["subsets"][key] = w
                    elif kind=="budget":
                        record["budget_multiplier"] = w
                    elif kind=="energy_budget":
                        record.setdefault("energy_budget_weights",[]).append([key,False,w])
                    elif kind=="separated_budget":
                        record.setdefault("energy_budget_weights",[]).append([*key,w])
                    elif kind=="contact":
                        record["contact_mode"] = "stretch"
                        record.setdefault("contact_counts",[]).append([key,w])
                    elif kind=="fragment_cover":
                        record["fragment_cover_version"] = 6
                        record.setdefault("fragment_cover_weights",[]).append([key,w])
                    elif kind=="fragment_steps":
                        record.setdefault("fragment_step_weights",[]).append([key,w])
                    elif kind=="frontier_count":
                        record.setdefault("frontier_count_weights",[]).append([key,w])
                    elif kind=="fragment_gradient":
                        record.setdefault("fragment_gradient_weights",[]).append([key,w])
                    elif kind=="force_transport":
                        record.setdefault("force_transport",[]).append([key,w])
                    elif kind=="scaled_fragment":
                        record.setdefault("scaled_fragments",[]).append([*key,w])
                    elif kind=="forbidden_five":
                        record.setdefault("forbidden_five",[]).append([*key,w])
                    elif kind=="packed_five":
                        record.setdefault("packed_five",[]).append([*key,w])
                    elif kind in ("five_histograms","six_histograms"):
                        record.setdefault(kind,[]).append([*key,w])
                    elif kind=="profile":
                        record.setdefault("profile_weights",[0]*len(profiles))[key] = w
                        for code,c in profiles[key][0].items():
                            if code:
                                effective[codes[code]] -= w*c
                    elif kind=="kernel":
                        record.setdefault("radial_kernels",[]).append([*key,w])
                        for code,c in self.weighted_kernel(box,*key).items():
                            if code:
                                effective[codes[code]] += w*c
                    else:
                        factor = isqrt(w*scale)
                        name = {"rank":"rank_distance_local","weighted_rank":"weighted_rank_local",
                                "tangent":"rank_trace_tangent","order":"order_local"}[kind]
                        block = dict(kind=name,
                                     basis=[[[0,1]]],factors=[[factor]])
                        if kind in ("rank","weighted_rank"):
                            block["cut"] = key
                            poly = self.rank_distance_polynomial(box,key)
                        elif kind=="tangent":
                            block["cut"],block["pivot"] = key
                            poly = self.centered_rank_polynomial(box,*key)
                        else:
                            block["pair"] = key
                            poly = self.ordered_difference(box,*key)
                        record["squares"].append(block)
                        for code,c in poly.items():
                            if code:
                                effective[codes[code]] += F(factor**2,scale)*c
                record["marginals"] = [[round(effective[j,k]) for k in range(5)] for j in range(len(orbits))]
                best,numeric = record,sol.fun
                if first_proof is None:
                    first_proof = record
                if numeric>float(inst.U)+.002 and numeric>last_checked+.015:
                    last_checked = numeric
                    certified = self.colored_floor(inst,support,best,bands=bands,cap_premise=cap_premise)
                    if certified>inst.U:
                        print(f"radial rank envelope {self.mask} cuts={len(seen)} exact_floor={float(certified):.9f}",flush=True)
                        return best,certified
            masses = sol.x[:-1].reshape(grid.shape)
            means = (masses*grid).sum(axis=1)
            var = (masses*(grid-means[:,None])**2).sum(axis=1)
            if best is not None and sol.fun==numeric:
                eligible = [j for j,o in enumerate(orbits) if support[o[0]][0]<support[o[0]][1] and
                            (self.split_edges is None or o[0] in self.split_edges)]
                if eligible:
                    j = max(eligible,key=lambda j:var[j])
                    e = orbits[j][0]
                    a,b = support[e]
                    target = max(a+(b-a)/5,min(b-(b-a)/5,F(float(means[j]))))
                    cut = branch._dyadic_between(a,b,target)
                    if cut is not None:
                        best["suggested_split"] = [e,str(cut)]
            if monotonic()>=deadline or step==rounds-1:
                break
            before = len(seen)
            available_histograms = histogram_sources if step in (0,2) else ()
            if available_histograms:
                radial_energy = (masses*energy).sum(axis=1)
                freq = np.stack([np.bincount(np.clip((16*q).astype(int),0,39),weights=m,minlength=40)
                                 for q,m in zip(grid,masses,strict=True)])
            for size,frontiers,occurrences in available_histograms:
                representatives = sorted(range(len(occurrences)),key=lambda k:np.dot(occurrences[k],radial_energy))[:3]
                kind = "five_histograms" if size==5 else "six_histograms"
                for index,(cap,leaves,base_floor) in enumerate(frontiers):
                    for k in representatives:
                        weights = np.asarray(occurrences[k])
                        if weights@radial_energy>=float(cap)-.001:
                            continue
                        penalties = fit_fragment_histogram(cap,leaves,weights@freq)
                        if not penalties or not any(penalties):
                            continue
                        lower = fragment_histogram_floor(cap,leaves,penalties,max(LOWER[size],base_floor) if size==6 else None)
                        prices = np.array([[max(penalties[l:h+1])/4096 for l,h in zip(low,high,strict=True)]
                                           for low,high in zip(bin_lo,bin_hi,strict=True)])
                        adjusted = ((prices+energy)*masses).sum(axis=1)
                        for h,counts in enumerate(occurrences):
                            signature = (index,h,penalties)
                            if (kind,signature) not in seen and np.dot(counts,adjusted)<float(lower)-1.e-5:
                                add(-np.asarray(counts)[:,None]*(prices+energy),-lower,(kind,signature))
                                seen.add((kind,signature))
                                self.histogram_cuts[size].add(signature)
            if self.transport_forces and inst.is_stationary:
                constraint = propose_force_transport(self.n,box,which,grid,masses)
                if constraint is not None:
                    witness,row = constraint
                    signature = ("force_transport",tuple(witness[0]),tuple(map(tuple,witness[1])))
                    if signature not in seen:
                        seen.add(signature)
                        add(-row,0,("force_transport",witness))
            pair_means = np.array([means[which[e]] for e in range(self.m)])
            pair_var = np.array([var[which[e]] for e in range(self.m)])
            add_cuts(propose_rank_distances(self.n,pair_means,pair_var,16))
            if self.weighted_rank:
                add_cuts(propose_weighted_rank_distances(self.n,pair_means,pair_var))
                individual,bundles = propose_forbidden_five(self.n,box,which,grid,masses,seen)
                for cut in individual:
                    vertices,intervals = cut
                    row = np.zeros_like(grid)
                    for edge,(a,b) in zip(combinations(vertices,2),intervals,strict=True):
                        k = which[pairs.index(edge)]
                        row[k] -= (cell_lo[k]*4096<a)|(cell_hi[k]*4096>b)
                    add(row,-1,("forbidden_five",cut))
                    seen.add(cut)
                for cut,hits,union in bundles:
                    _,limits = cut
                    row = np.zeros_like(grid)
                    for e,(a,b) in enumerate(limits):
                        if union>>e&1:
                            k = which[e]
                            row[k] -= (cell_lo[k]*4096<a)|(cell_hi[k]*4096>b)
                    add(row,-hits,("packed_five",cut))
                    seen.add(cut)
            exponents = [(masses*unit**k).sum(axis=1) for k in range(5)]
            spectral_rows(masses,means,exponents)
            pool = propose_rank_distances(self.n,pair_means,np.zeros(self.m),20)
            if center is not None:
                pool.append(center)
            violated = []
            for cut in pool:
                pivot = tuple(round(4096*float(pair_means[pairs.index(p)])) for p in combinations(cut[0],2))
                poly = self.centered_rank_polynomial(box,cut,pivot)
                value = float(poly.get(0,0))+sum(float(c)*exponents[codes[k][1]][codes[k][0]] for k,c in poly.items() if k)
                if value < -1.e-6:
                    violated.append((-value/len(pivot),cut,pivot))
            for _,cut,pivot in sorted(violated,reverse=True)[:12]:
                add_tangent(cut,pivot)
            if len(seen)==before:
                break
        if best is None:
            return None,None
        if self.partition_fragments and sol.success:
            radial_energy = (masses*energy).sum(axis=1)
            estimates = [sum(radial_energy[which[e]] for e in edges) for edges in self.partition_fragments]
            print(f"relaxed embedded energies {self.mask}: "+", ".join(f"{v:.5f}" for v in estimates),flush=True)
        floor = self.colored_floor(inst,support,best,bands=bands,cap_premise=cap_premise)
        if conservative and first_proof is not best and numeric-float(floor)>.03:
            first_floor = self.colored_floor(inst,support,first_proof,bands=bands,cap_premise=cap_premise)
            if first_floor>floor:
                best,floor = first_proof,first_floor
        if 0<=inst.U-floor<F(1,50):
            finer = dict(best,radial_slices=1024)
            higher = self.colored_floor(inst,support,finer,bands=bands,cap_premise=cap_premise)
            if higher>floor:
                best,floor = finer,higher
        if (conservative or getattr(self,"probe_orbit_splits",False)) and not fine and floor<=inst.U and rows and sol.success:
            # A maximum-orbit split makes every member low in the left child.
            # In the right child at least one member is high. Probe these two
            # necessary conditions with the existing relaxed marginal model.
            # The scores select a split only; both children still get exact proofs.
            candidates = []
            for j,o in enumerate(orbits):
                a,b = support[o[0]]
                if a>=b or self.split_edges is not None and o[0] not in self.split_edges:
                    continue
                occupied = np.flatnonzero(masses[j]>1.e-5)
                if len(occupied)<2:
                    continue
                cumulative = np.cumsum(masses[j])
                gaps = [(grid[j,y]-grid[j,x],(grid[j,y]+grid[j,x])/2) for x,y in zip(occupied,occupied[1:])
                        if .08<cumulative[x]<.92 and grid[j,y]>grid[j,x]]
                if gaps:
                    width,pivot = max(gaps)
                    cut = branch._dyadic_between(a,b,F(float(pivot))) if float(a)<pivot<float(b) else None
                    if cut is not None:
                        candidates.append((float(var[j])+width**2/4,j,cut))
            base_matrix = vstack(rows,format="csr")
            equal_matrix = vstack(equalities,format="csr")
            winning = None
            for _,j,cut in sorted(candidates,reverse=True)[:6]:
                improvements = []
                for left_side in (True,False):
                    branch_row = np.zeros_like(grid)
                    branch_row[j] = (grid[j]>float(cut)).astype(float) if left_side else -(grid[j]>=float(cut)).astype(float)
                    with catch_warnings():
                        filterwarnings("ignore",message="Unrecognized options detected",category=OptimizeWarning)
                        trial = linprog(objective,A_ub=vstack((base_matrix,sparse(branch_row,-1.))),
                                        b_ub=[*rhs,0 if left_side else -1/len(orbits[j])],
                                        A_eq=equal_matrix,b_eq=eq_rhs,bounds=(0,None),method="highs",
                                        options={"threads":1,"parallel":False,"time_limit":.6})
                    if not trial.success:
                        break
                    improvements.append(max(0.,min(trial.fun-numeric,max(.08,float(inst.U)-float(floor)+.06))))
                if len(improvements)==2:
                    merit = min(improvements)+.2*max(improvements)
                    if merit>1.e-5 and (winning is None or merit>winning[0]):
                        winning = merit,orbits[j][0],cut
            if winning is not None:
                self.branch_choice = [winning[1],str(winning[2])]
                best["suggested_split"] = self.branch_choice
                if getattr(self,"probe_orbit_splits",False):
                    print(f"radial split proposal {self.mask} edge={winning[1]} q={float(winning[2]):.7f} merit={winning[0]:.6f}",flush=True)
        if not fine and 0<=inst.U-floor<F(1,25):
            useful = [b["cut"] for b in best["squares"] if b["kind"]=="rank_distance_local"]
            refined,value = self.radial_rank_envelope(inst,support,seconds,bands,fine=True,seeds=useful,cap_premise=cap_premise)
            if value is not None and value>floor:
                best,floor = refined,value
        print(f"radial rank envelope {self.mask} cuts={len(seen)} exact_floor={float(floor):.9f}",flush=True)
        return best,floor

    @lru_cache(maxsize=32)
    def contact_rows(self,inst,box):
        require(self.mixtures is None,"contact counts require physical edge colors")
        by_type = [[q for e,q in enumerate(box) if (self.mask>>e)&1==t] for t in range(2)]
        outer = [(F((64*min(q[0] for q in group)).__floor__(),64),
                  F((64*max(q[1] for q in group)).__ceil__(),64)) if group else (F(1),F(1))
                 for group in by_type]
        subs = list(induced(self.n,self.mask,(5,6)))
        larger = [sum(1<<e for e in edges) for _,_,edges in induced(self.n,self.mask,range(6,self.n+1))]
        orbits = self.edge_orbits()
        rows = {}
        for level in (F(7,8),F(3,4),F(1,2)):
            l,h = base.radial_sublevel(POTENTIAL,level)
            for cap in (outer[1][1],min(outer[1][1],F(5,2))):
                near = ((max(outer[0][0],l),min(outer[0][1],h)),(outer[1][0],cap))
                forbidden = set()
                for size,code,edges in subs:
                    if impossible_contact_box(inst,size,code,near):
                        bits = sum(1<<e for e in edges if not
                                   (near[self.mask>>e&1][0]<=box[e][0]<=box[e][1]<=near[self.mask>>e&1][1]))
                        forbidden.add(bits)
                cuts = dict.fromkeys(forbidden,1)
                for mask in larger:
                    within = [b for b in forbidden if b&mask==b]
                    if len(within)<2:
                        continue
                    hits = contact_hit_count(within)
                    if hits>=2:
                        union = 0
                        for b in within:
                            union |= b
                        cuts[union] = max(cuts.get(union,0),hits)
                for bits,k in cuts.items():
                    counts = tuple(sum(bits>>e&1 for e in orbit) for orbit in orbits)
                    key = near,counts
                    rows[key] = max(rows.get(key,0),k)
        return tuple((near,counts,k) for (near,counts),k in sorted(rows.items()))

    @lru_cache(maxsize=8)
    def stretch_rows(self,inst,box):
        """Integral upper bounds on stretched bonds outside an induced fragment."""
        require(inst.is_stationary and inst.n==N and self.mixtures is None,"stretch counts need the parent sublevel")
        floors = [radial_floor(Interval.rational(a,b),self.mask>>e&1) for e,(a,b) in enumerate(box)]
        strong = {e for e in range(self.m) if not (self.mask>>e&1)}
        regions = [(strong,inst.U-sum(floors))]
        for size,code,edges in induced(self.n,self.mask,SIZES):
            inside = sum(floors[e] for e in edges)
            bound = max(inside,LOWER[size],self.local_fragment_floors.get(edges,inside))
            if self.fragment_bounds is not None and self.fragment_bounds[size,code] is not None:
                bound = max(bound,self.fragment_bounds[size,code])
            regions.append((strong.difference(edges),inst.U-sum(floors)+inside-bound))
        orbits = self.edge_orbits()
        rows = {}
        for cut in (F(5,4),F(7,5),F(8,5),F(9,5),F(2)):
            crossing = {e:max(F(0),radial_floor(Interval.rational(cut,box[e][1]),0)-floors[e])
                        for e in strong if box[e][0]<cut<=box[e][1]}
            if not crossing:
                continue
            near = ((cut,max(box[e][1] for e in strong)),(F(0),max(b for a,b in box)))
            for outside,slack in regions:
                selected = outside.intersection(crossing)
                if not selected:
                    continue
                # Even the least expensive k stretched edges spend the sum
                # of the k smallest corresponding radial increments.
                available = slack
                hits = len(selected)
                for cost in sorted(crossing[e] for e in selected):
                    if cost>available:
                        break
                    available -= cost
                    hits -= 1
                if hits:
                    counts = tuple(sum(e in selected for e in orbit) for orbit in orbits)
                    rows[near,counts] = max(hits,rows.get((near,counts),0))
        return tuple((near,counts,k) for (near,counts),k in sorted(rows.items()))

    def force_projection(self,box,profile,i,k,sign):
        """Separable necessary inequality from the force at i along x_i-x_k."""
        require(self.mixtures is None and type(i) is int and type(k) is int and 0<=i<self.n
                and 0<=k<self.n and i!=k and sign in (-1,1),"invalid projected force")
        poly = defaultdict(F)
        channels = {}
        pairs = census.edges(self.n)
        def edge(a,b):
            return pairs.index(tuple(sorted((a,b))))
        ik = edge(i,k)
        channels[ik] = (2*sign,0,0)
        for j in range(self.n):
            if j in (i,k):
                continue
            e,jk = edge(i,j),edge(j,k)
            a,b = box[ik]
            d,f = box[jk]
            center = (a+b-d-f)/2
            radius = (b-a+f-d)/2
            # gamma_e*(q_ik-q_jk) splits into center*gamma_e,
            # p_e*(q_ik-q_jk-center), and an error of size <= radius*|gamma_e-p_e|.
            channels[e] = (sign,sign*center,radius)
            delta = {0:a-d-center,moment_code((ik,)):b-a,moment_code((jk,)):d-f}
            approx = {l*moment_code((e,)):c for l,c in enumerate(profile[box[e]])}
            for m,v in polynomial_product(approx,delta).items():
                poly[m] += sign*v
        return poly,channels

    def joint_force_errors(self,box,projections,scale,other=None):
        # Add stationary equations before bounding their common gamma errors.
        # The same (gamma_e-p_e)*(q_f-mid_f) occurs in several projections.
        pairs = census.edges(self.n)
        ix = {p:e for e,p in enumerate(pairs)}
        def edge(i,j):
            return ix[min(i,j),max(i,j)]
        coefficients = Counter()
        for i,k,sign,w in projections:
            for j in range(self.n):
                if j not in (i,k):
                    e = edge(i,j)
                    coefficients[e,edge(i,k)] += sign*w
                    coefficients[e,edge(j,k)] -= sign*w
        # Express both contributions as coefficients on 2*x_f-1.
        coefficients = {key:F(w,scale)*(box[key[1]][1]-box[key[1]][0])/2 for key,w in coefficients.items()}
        for key,w in (other or {}).items():
            coefficients[key] = coefficients.get(key,0)+w
        group = self.group()
        averaged = Counter()
        for (e,f),value in coefficients.items():
            if value:
                for perm in group:
                    averaged[perm[e],perm[f]] += value
        errors = [F(0)]*self.m
        for (e,f),value in averaged.items():
            errors[e] += abs(value)/len(group)
        return errors

    @lru_cache(maxsize=2)
    def induced_profiles(self,box,geometry=False):
        """Pull each fragment's separable geometric inequality back to parent edges."""
        profiles = []
        for size,code,edges in induced(self.n,self.mask,SIZES):
            if (size,code) not in self.fragment_profiles:
                continue
            constant,functions,*extra = self.fragment_profiles[size,code]
            raw = sum(((self.mask>>e)&1)<<j for j,e in enumerate(edges))
            permutation = canonical_edge_map(size,raw,code)
            poly = defaultdict(F,{0:constant})
            energy = {}
            for j,e in enumerate(edges):
                lo,hi,weight,coeffs = functions[permutation[j]]
                a,b = box[e]
                require(lo<=a<b<=hi,"parent edge lies outside fragment profile")
                offset,span = (a-lo)/(hi-lo),(b-a)/(hi-lo)
                energy[e] = weight
                for k in range(len(coeffs)):
                    poly[k*moment_code((e,))] -= sum(c*comb(l,k)*offset**(l-k)*span**k
                                                      for l,c in enumerate(coeffs) if l>=k)
            if geometry:
                versions = (True,"projected","radial_quartic")
                require(geometry in versions and len(extra)>versions.index(geometry),"missing fragment square decomposition")
                which = versions.index(geometry)
                parent_box,positive = extra[which]
                labels = dict(zip(permutation,edges,strict=True))
                for mon,c in rebase_geometry(parent_box,positive,box,labels).items():
                    poly[mon] += c
            profiles.append((poly,energy))
        return tuple(profiles)

    def moment_orbits(self,mask=0, degree_limit=4):
        require(mask==self.mask,"unexpected moment group")
        return self.index_moments(self.m,self.group(),degree_limit)

    @staticmethod
    @lru_cache(maxsize=1)
    def index_moments(edge_count,group,degree_limit):
        images = [tuple(1 << (3*e) for e in p) for p in group]
        ids, reps = {}, []
        for degree in range(degree_limit+1):
            for a in combinations_with_replacement(range(edge_count),degree):
                if moment_code(a) in ids:
                    continue
                idx = len(reps)
                reps.append(a)
                for p in images:
                    ids[sum(p[e] for e in a)] = idx
        return ids,reps

    def young_squares(self,ids, mons=None, classes=None, n_moments=None, involution=None):
        """Propose polynomial bases by row symmetrization and column alternation."""
        import numpy as np
        pairs = base.census.edges(self.n)
        if mons is None:
            mons = [a for k in range(4) for a in combinations_with_replacement(range(self.m),k)]
        if classes is None:
            classes = [tuple(range(self.n))]
        if n_moments is None:
            n_moments = len(self.moment_orbits(self.mask)[1])
        codes = [moment_code(a) for a in mons]
        index = {a:i for i,a in enumerate(mons)}
        multiplic = np.array([[ids[a+b] for b in codes] for a in codes],dtype=np.int32)
        @lru_cache(maxsize=5040)
        def action(p):
            edges = [pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
            return np.array([index[tuple(sorted(edges[e] for e in a))] for a in mons],dtype=np.int16)
        for vectors,norms in self.young_vectors(len(mons),classes,action,involution):
            basis = [[[codes[i],int(a)] for i,a in zip(inds,coeff)] for inds,coeff in vectors]
            coefficients = []
            for i,(I,a) in enumerate(vectors):
                for j,(J,b) in enumerate(vectors[:i+1]):
                    counts = np.bincount(multiplic[np.ix_(I,J)].ravel(),weights=np.outer(a,b).ravel(),
                                         minlength=n_moments)
                    coefficients.append(-counts*(1 if i==j else np.sqrt(2))/(norms[i]*norms[j]))
            yield basis,norms,np.stack(coefficients)

    def young_vectors(self,size,classes,action,involution=None):
        import numpy as np
        from scipy.linalg import qr
        def swap(i,j):
            permutation = list(range(self.n))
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
    def colored_minor(self,box, rows, cols,origin=0):
        pairs = base.census.edges(self.n)
        entries = {}
        for i in rows:
            for j in cols:
                terms = defaultdict(int)
                for a,b,sign in ((origin,i,1),(origin,j,1),(i,j,-1)):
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

    def colored_classes(self,mask):
        pairs = base.census.edges(self.n)
        def twins(i,j):
            if self.marked_face is not None and any((i in part)!=(j in part) for part in self.marked_face):
                return False
            return all((i in pairs[e])==(j in pairs[e]) for e in self.fixed) and all((mask>>pairs.index(tuple(sorted((i,k)))) ^
                        mask>>pairs.index(tuple(sorted((j,k))))) & 1 == 0
                       for k in range(self.n) if k not in (i,j))
        return sorted({tuple(j for j in range(self.n) if j==i or twins(i,j)) for i in range(self.n)})

    @lru_cache(maxsize=8192)
    def harmonic_kernel(self,box,kind,i,j):
        """Integer-scaled Gram entries of centered positions or real spherical harmonics."""
        if isinstance(kind,tuple) and kind[0] in ("star_tensor","fragment_tensor"):
            v,profile,ceiling = kind[1]
            slack = self.energy_slack(box,profile,ceiling,v,induced_floor=kind[0]=="fragment_tensor")
            return polynomial_product(slack,self.harmonic_kernel(box,"tensor",i,j))
        if kind in ("area","volume"):
            order = 2 if kind=="area" else 3
            labels = tuple(combinations(range(1,self.n),order))
            # The inner product of two exterior products is their mixed Gram minor.
            return self.colored_minor(box,labels[i],labels[j])
        pairs=base.census.edges(self.n)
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
        if isinstance(kind,tuple) and kind[0]=="plane_tensor":
            a,b = pairs[kind[1]]
            require(i not in (a,b) and j not in (a,b),"invalid projected vertex")
            axis = distance(a,b)
            def transverse(v,w):
                dot = combine((1,distance(a,v)),(1,distance(a,w)),(-1,distance(v,w)))
                proj_v = combine((1,axis),(1,distance(a,v)),(-1,distance(b,v)))
                proj_w = combine((1,axis),(1,distance(a,w)),(-1,distance(b,w)))
                return combine((2,polynomial_product(axis,dot)),(-1,polynomial_product(proj_v,proj_w)))
            h = transverse(i,j)
            # The transverse vectors live in dimension two. Their second
            # harmonic Gram has entries 2*dot^2-|v|^2*|w|^2.
            return combine((2,polynomial_product(h,h)),
                           (-1,polynomial_product(transverse(i,i),transverse(j,j))))
        if kind=="center":
            pieces=[(-self.n**2,distance(i,j))]
            pieces.extend((self.n,distance(i,k)) for k in range(self.n))
            pieces.extend((self.n,distance(j,k)) for k in range(self.n))
            pieces.extend((-2,distance(a,b)) for a,b in pairs)
            return combine(*pieces)
        a,b=pairs[i]
        c,d=pairs[j]
        twice_dot=combine((1,distance(a,d)),(1,distance(b,c)),(-1,distance(a,c)),(-1,distance(b,d)))
        if kind=="direction":
            return twice_dot
        d2=polynomial_product(twice_dot,twice_dot)
        norm=polynomial_product(distance(a,b),distance(c,d))
        if kind=="tensor":
            return combine((3,d2),(-4,norm))
        if kind=="harmonic3":
            return combine((5,polynomial_product(twice_dot,d2)),(-12,polynomial_product(twice_dot,norm)))
        base.require(kind=="harmonic4","invalid harmonic kernel")
        return combine((35,polynomial_product(d2,d2)),(-120,polynomial_product(d2,norm)),
                       (48,polynomial_product(norm,norm)))

    def harmonic_scaling(self,kind):
        if isinstance(kind,tuple) and kind[0] in ("star_tensor","fragment_tensor"):
            return 4*4096**2
        if isinstance(kind,tuple) and kind[0]=="plane_tensor":
            return 16*4096**4
        return {"center":(2*self.n**2)*4096,"tensor":4*4096**2,"harmonic4":16*4096**4,
                "direction":8192,"harmonic3":8192**3,"area":8192**2,"volume":8192**3}[kind]

    def harmonic_offset(self,edge):
        return 0 if edge<0 else (1+edge//self.m)*moment_code([edge%self.m])

    def signed_volume_product(self,box):
        require(self.face_sign in (-1,1),"signed volume lacks an oriented domain")
        if self.marked_face is not None:
            face,guests = self.marked_face
            return self.oriented_volume_product(box,face,guests,self.face_sign)
        require(self.n==5 and self.fixed==(9,),"invalid five-vertex signed volume")
        # The mixed Gram determinant is the product of the two signed
        # tetrahedron volumes (up to a positive common scale).
        return {k:self.face_sign*v for k,v in self.colored_minor(box,(1,2,3),(1,2,4)).items()}

    def oriented_volume_product(self,box,face,guests,sign):
        a,b,c = face
        i,j = guests
        order1,order2 = (b,c,i),(b,c,j)
        parity = sum(v>w for part in (order1,order2) for v,w in combinations(part,2))
        minor = self.colored_minor(box,tuple(sorted(order1)),tuple(sorted(order2)),a)
        return {k:sign*(-1)**parity*v for k,v in minor.items()}

    def height_volume_products(self,box):
        if self.marked_face is None or len(self.marked_face)!=3:
            return {}
        face,positive,negative = self.marked_face
        return {(i,j):self.oriented_volume_product(box,face,(i,j),1 if (i in positive)==(j in positive) else -1)
                for i,j in combinations(sorted((*positive,*negative)),2)}

    @lru_cache(maxsize=128)
    def normal_volume_row(self,box,vertex,guest,direction,focus):
        require(self.marked_face is not None and len(self.marked_face)==3 and direction in (-1,1),
                "normal force lacks a joint height domain")
        face,positive,negative = self.marked_face
        others = sorted((*positive,*negative))
        require(len(others)==self.n-3 and type(vertex) is int and 0<=vertex<self.n and guest in others,
                "incomplete normal force support")
        pairs = census.edges(self.n)
        row = defaultdict(F)
        # Multiply the normal equilibrium at this vertex by the specified
        # guest height. Anchor heights vanish. Each of the two resulting
        # height products has a known sign, even when their difference does not.
        for v in range(self.n):
            if v==vertex or v in face and vertex in face:
                continue
            e = pairs.index(tuple(sorted((vertex,v))))
            low,high,slope = affine_gamma_envelope(*box[e],focus)
            for point,weight in ((v,direction),(vertex,-direction)):
                if point in face:
                    continue
                signed = weight if (guest in positive)==(point in positive) else -weight
                intercept = high if signed>0 else low
                volume = self.oriented_volume_product(box,face,(guest,point),1)
                for mon,c in volume.items():
                    row[mon] += weight*intercept*c
                    row[mon+moment_code((e,))] += weight*slope*c
        return {m:c for m,c in row.items() if c}

    @lru_cache(maxsize=16)
    def singleton_involution(self,mask):
        classes=self.colored_classes(mask)
        fixed={i for g in classes if len(g)>1 for i in g}
        pairs=base.census.edges(self.n)
        for p in permutations(range(self.n)):
            if all(i==j for i,j in enumerate(p)) or any(p[i]!=i for i in fixed):
                continue
            if any(tuple(sorted(p[i] for i in pairs[e]))!=pairs[e] for e in self.fixed):
                continue
            if self.marked_face is not None and any({p[i] for i in part}!=set(part) for part in self.marked_face):
                continue
            if all(p[p[i]]==i for i in range(self.n)) and all(
                    (mask>>e&1)==(mask>>pairs.index(tuple(sorted((p[i],p[j]))))&1)
                    for e,(i,j) in enumerate(pairs)):
                return p
        return None

    def harmonic_squares(self,mask,box,kind,basis_ids,ny,extended):
        import numpy as np
        from scipy.sparse import csr_matrix
        vertex=kind=="center"
        slots=range(self.n if vertex else self.m)
        labels=[(i,e) for i in slots for e in ([-1] if kind=="harmonic4" else range(-1,(2*self.m) if extended else self.m))]
        index={x:i for i,x in enumerate(labels)}
        pairs=base.census.edges(self.n)
        @lru_cache(maxsize=256)
        def action(p):
            edges=[pairs.index(tuple(sorted((p[a],p[b])))) for a,b in pairs]
            return np.asarray([index[p[i] if vertex else edges[i],-1 if e<0 else self.m*(e//self.m)+edges[e%self.m]]
                               for i,e in labels],dtype=np.int16)
        if mask == 0:
            permutations_used = []
            for i in range(self.n-1):
                p=list(range(self.n))
                p[i],p[i+1]=p[i+1],p[i]
                permutations_used.append(tuple(p))
        else:
            permutations_used = [p for p in permutations(range(self.n))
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
                k=self.harmonic_offset(e)+self.harmonic_offset(f)
                poly=self.harmonic_kernel(box,kind,a,b)
                for mon,value in poly.items():
                    rr.append(count)
                    cc.append(basis_ids[k+mon])
                    values.append(value/self.harmonic_scaling(kind))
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
        for vectors,norms in self.young_vectors(size,self.colored_classes(mask),action,self.singleton_involution(mask)):
            basis=[[[list(labels[i]),int(a)] for i,a in zip(inds,coeff)] for inds,coeff in vectors]
            cs=[]
            for i,(I,a) in enumerate(vectors):
                for j,(J,b) in enumerate(vectors[:i+1]):
                    h=np.bincount(orbs[np.ix_(I,J)].ravel(),weights=np.outer(a,b).ravel(),minlength=count)
                    cs.append(-(h@matrix)*(1 if i==j else np.sqrt(2))/(norms[i]*norms[j]))
            yield basis,norms,np.stack(cs)

    def colored_subsets(self):
        orbits = self.edge_orbits()
        rows = {}
        for size, code, edges in induced(self.n, self.mask, range(5, self.n)):
            counts = tuple(len(set(edges).intersection(o)) for o in orbits)
            weak = code.bit_count()
            if self.mixtures is not None:
                weak = sum(F(count*sum(m for is_weak,m,_,_ in mixture if is_weak),len(orbit))
                           for count,orbit,mixture in zip(counts,orbits,self.mixtures,strict=True))
            lower = max(LOWER[size], -len(edges) + (1 - TAU)*weak)
            if self.fragment_bounds is not None:
                require(self.mixtures is None,"colored fragment rows require the actual weak graph")
                child = self.fragment_bounds[size,code]
                if child is not None:
                    lower = max(lower,child)
            if edges in self.local_fragment_floors:
                lower = max(lower,self.local_fragment_floors[edges])
            rows[counts] = max(rows.get(counts, lower), lower)
        for terms,floor,_ in self.marked_rows:
            counts = tuple(sum(terms.get(e,0) for e in orbit) for orbit in orbits)
            rows[counts] = max(rows.get(counts,floor),floor)
        return tuple(sorted(rows.items()))

    @lru_cache(maxsize=32)
    def fragment_histogram_counts(self,size=5):
        orbits = self.edge_orbits()
        return tuple(sorted({tuple(len(set(edges).intersection(o)) for o in orbits)
                             for _,code,edges in induced(self.n,self.mask,(size,)) if code==0}))

    def dilation_rows(self):
        # Each uniformly dilated subset remains a physical point cluster.
        # Its unconditional energy floor holds even when scaling changes its graph.
        orbits = self.edge_orbits()
        rows = {}
        for size,_,subset in induced(self.n,self.mask,range(5,self.n)):
            edges = set(subset)
            counts = tuple(len(edges.intersection(o)) for o in orbits)
            rows[counts] = max(rows.get(counts,LOWER[size]),LOWER[size])
        return tuple(sorted(rows.items()))

    @lru_cache(maxsize=4)
    def frontier_count_rows(self,inst,box):
        orbits = self.edge_orbits()
        zero = (0,)*len(orbits)
        covers = {key:self.maximum_covers.get(key,()) for key in self.frontier_contacts}
        outside = complement_fragment_floors(self.mask,box,self.fragment_bounds,covers,self.local_fragment_floors,self.n,packing=True)
        result = {}
        for size,code,edges in induced(self.n,self.mask,sorted({s for s,_ in self.frontier_contacts})):
            if (size,code) not in self.frontier_contacts:
                continue
            bits = sum(((self.mask>>e)&1)<<i for i,e in enumerate(edges))
            mapping = canonical_edge_map(size,bits,code)
            counts = tuple(len(set(edges).intersection(o)) for o in orbits)
            ceiling = inst.U-outside[edges]
            known = self.local_fragment_floors.get(edges,self.fragment_bounds[size,code])
            if known is None:
                continue
            for labels,cut,above,cap,levels in self.frontier_contacts[size,code]:
                selected = {e for e,k in zip(edges,mapping,strict=True) if k in labels}
                hits = tuple(len(selected.intersection(o)) for o in orbits)
                # Under the cap, each real configuration belongs to a leaf
                # with energy >= v and at least h hits. All slopes are nonnegative.
                if ceiling<cap:
                    required = min((h for h,v in levels if v<=ceiling),default=len(labels)+1)
                    if required:
                        key = zero,hits,cut,above,F(1)
                        result[key] = max(required,result.get(key,0))
                for loss in (F(1,16),F(1,4),F(1)):
                    base_floor = min([cap,*(v+loss*h for h,v in levels)])
                    if base_floor>known+F(1,256):
                        key = counts,hits,cut,above,loss
                        result[key] = max(base_floor,result.get(key,base_floor))
        return tuple((counts,hits,cut,above,floor,loss) for (counts,hits,cut,above,loss),floor in sorted(result.items()))

    @lru_cache(maxsize=16)
    def scaled_fragment_rows(self,inst,t):
        require(t>0 and self.gradient_short_cut is not None and (self.fragment_bounds is not None or
                self.n==5 and self.unconditional_fragment_lower is not None) and
                self.mixtures is None,"scaled fragment lacks its physical support")
        short,long = morse_color_roots(TAU)
        eps = F(1,1<<24)
        least = max(inst.r_min,self.gradient_short_cut,short.bounds()[1]+eps)
        good = ((least**2/t**2,(long.bounds()[0]-eps)**2/t**2),
                (max(least,long.bounds()[1]+eps)**2/t**2,inst.diameter**2/t**2))
        good = tuple((a,min(b,inst.diameter**2/t**2)) for a,b in good)
        orbits = self.edge_orbits()
        rows = set()
        for size,code,edges in induced(self.n,self.mask,range(5,self.n+int(self.unconditional_fragment_lower is not None))):
            floor = self.unconditional_fragment_lower if size==self.n else self.fragment_bounds.get((size,code))
            floor = max(LOWER[size],floor if floor is not None else LOWER[size])
            counts = tuple(len(set(edges).intersection(o)) for o in orbits)
            # The uniformly scaled points form a physical fragment at every scale.
            # A color/support change costs at most the difference to the universal floor.
            rows.add((counts,floor,floor-LOWER[size]))
        return good,tuple(sorted(rows))


    @lru_cache(maxsize=16)
    def energy_slack(self, box, profile, ceiling, vertex=None, induced_floor=False):
        # On the sublevel an induced (n-1)-cluster lower bound also caps
        # the energy of the excluded vertex's incident edges.
        require(ceiling is not None and len(profile)==len(set(box)), "missing energy sublevel")
        coeffs = dict(zip(sorted(set(box)),profile,strict=True))
        slack = defaultdict(F)
        if vertex is None:
            selected = set(range(self.m))
            slack[0] = ceiling
        else:
            require(type(vertex) is int and 0<=vertex<self.n, "invalid incident energy support")
            selected = {e for e,pair in enumerate(census.edges(self.n)) if vertex in pair}
            previous = LOWER[self.n-1]
            if induced_floor:
                require(self.fragment_bounds is not None and self.mixtures is None,
                        "missing proved fragment floor for an incident energy localizer")
                pairs = census.edges(self.n)
                vertices = [i for i in range(self.n) if i!=vertex]
                raw = sum((self.mask>>pairs.index(pair)&1)<<i for i,pair in enumerate(combinations(vertices,2)))
                child = census.canonical(self.n-1,raw)[0]
                value = self.fragment_bounds[self.n-1,child]
                if value is not None:
                    previous = max(previous,value)
                edges = tuple(pairs.index(pair) for pair in combinations(vertices,2))
                if edges in self.local_fragment_floors:
                    previous = max(previous,self.local_fragment_floors[edges])
            slack[0] = ceiling-previous
        if self.mixtures is None:
            groups = [((e,),[(self.mask>>e&1,1,*box[e])]) for e in range(self.m)]
        else:
            groups = zip(self.edge_orbits(),self.mixtures,strict=True)
        for orbit,mixture in groups:
            if not selected.intersection(orbit):
                continue
            require(selected.issuperset(orbit), "mixed support has no invariant type counts on this subset")
            lo,hi = box[orbit[0]]
            b,a = map(F,coeffs[lo,hi])
            # The polynomial coefficients are shared on the orbit. The
            # type-specific constants sum to a fixed, permutation-invariant value.
            for weak,count,l,h in mixture:
                c = base.pair_moment_floor(POTENTIAL,l,h,b,a)
                if weak and not a and not b:
                    c = max(c,-TAU)
                c = F((c*(1<<32)).__floor__(),1<<32)
                slack[0] -= count*c
            for e in orbit:
                width = hi-lo
                mon = moment_code((e,))
                slack[0] -= b*lo+a*lo*lo
                slack[mon] -= (b+2*a*lo)*width
                slack[2*mon] -= a*width**2
        return {m:v for m,v in slack.items() if v}

    def localizer_block(self, poly, ids, ny, codes=None):
        import numpy as np
        if codes is None:
            codes = [0]+[moment_code((e,)) for e in range(self.m)]
        rows = []
        for i,a in enumerate(codes):
            for j,b in enumerate(codes[:i+1]):
                row = np.zeros(ny)
                for k,c in poly.items():
                    row[ids[a+b+k]] -= float(c)
                rows.append(row*(1 if i==j else np.sqrt(2)))
        yield [[[code,1]] for code in codes],np.ones(len(codes)),np.stack(rows)

    def mean_polynomial(self,box,kind):
        require(self.mean_cell is not None,"orbit mean localizer lacks its covering cell")
        orbit,lo,hi = self.mean_cell
        lower = {0:sum(box[e][0] for e in orbit)/len(orbit)-lo}
        lower.update({moment_code((e,)):(box[e][1]-box[e][0])/len(orbit) for e in orbit})
        upper = {k:-c for k,c in lower.items()}
        upper[0] += hi-lo
        if kind=="mean_lower":
            return lower
        if kind=="mean_upper":
            return upper
        require(kind=="mean_window","invalid orbit mean localizer")
        return polynomial_product(lower,upper)

    def ordered_difference(self,box,e,f):
        require((e,f) in self.order,"unproved orbit-maximum inequality")
        a,b = box[e]
        l,h = box[f]
        return {0:a-l,moment_code((e,)):b-a,moment_code((f,)):l-h}

    @lru_cache(maxsize=6)
    def inherited_geometry(self,box,index=0):
        require(self.geometry_budget is not None,"missing geometric budget polynomial")
        data = self.geometry_budget if index==0 else self.geometry_budget["ancestors"][index-1]
        return rebase_geometry(data["box"],data["polynomial"],box,range(self.m))

    @lru_cache(maxsize=16)
    def inherited_scalar_tangent(self,box,index,rule):
        data = self.geometry_budget if index==0 else self.geometry_budget["ancestors"][index-1]
        actions,factors,scale = data["scalar_tangents"]
        unit = 256
        pivot = tangent_pivot(data,box,rule)
        term_set = {mon for f in factors for mon,w in f}
        total = Counter()
        for p in actions:
            image = {mon:tuple(sorted(p[e] for e in mon)) for mon in term_set}
            values = {mon:(unit**2 if not out else unit*pivot[out[0]] if len(out)==1 else pivot[out[0]]*pivot[out[1]])
                      for mon,out in image.items()}
            for f in factors:
                h = sum(w*values[mon] for mon,w in f)
                if h:
                    total[()] -= h*h
                    for mon,w in f:
                        total[image[mon]] += 2*h*w*unit**2
        divisor = scale**2*len(actions)*unit**4
        poly = {mon:F(v,divisor) for mon,v in total.items() if v}
        return rebase_geometry(data["box"],poly,box,range(self.m))

    @lru_cache(maxsize=16)
    def inherited_center_tangent(self,box,index,rule):
        data = self.geometry_budget if index==0 else self.geometry_budget["ancestors"][index-1]
        actions,factors,scale = data["center_tangents"]
        pivot = tangent_pivot(data,box,rule)
        pairs = census.edges(self.n)
        unit = 256
        terms = Counter()
        for p in actions:
            for rows in factors:
                h = [sum(c*(unit if k<0 else pivot[p[k]]) for k,c in row) for row in rows]
                for e,(i,j) in enumerate(pairs):
                    edge = p[e]
                    terms[edge,-1] += h[i]*h[j]
                    for index1,index2 in ((i,j),(j,i)):
                        if h[index1]:
                            coeff = -unit*h[index1]
                            for k,c in rows[index2]:
                                terms[edge,-1 if k<0 else p[k]] += coeff*c
        # For centered coefficients the Cartesian Gram bilinear form is
        # -a^T D b/2, with D the physical squared-distance matrix. This is
        # 2*a^T G*b-b^T G*b at b evaluated at the reference moment point.
        total = Counter()
        for (e,k),v in terms.items():
            lo,hi = data["box"][e]
            mon = () if k<0 else (k,)
            total[mon] += v*int(lo*4096)
            total[tuple(sorted((*mon,e)))] += v*int((hi-lo)*4096)
        divisor = scale**2*self.n**2*unit**2*len(actions)*4096
        return rebase_geometry(data["box"],{mon:F(v,divisor) for mon,v in total.items() if v},box,range(self.m))

    @lru_cache(maxsize=16)
    def separated_energy_budget(self,box,index,kind):
        data = self.geometry_budget if index==0 else self.geometry_budget["ancestors"][index-1]
        require(kind in ("separated","separated_radial"),"invalid separable energy minorant")
        local = data
        if kind=="separated_radial":
            poly = Counter(self.inherited_geometry(box,index))
            poly.update(self.inherited_scalar_tangent(box,index,"radial"))
            if data.get("center_tangents"):
                poly.update(self.inherited_center_tangent(box,index,"radial"))
            labels = quadratic_labels(self.m)
            local = dict(data,box=box,polynomial={labels[k]:v for k,v in poly.items() if v})
        result = geometric_interval_budget(box,local)
        require(result is not None,"empty radial domain for a separable minorant")
        slack,table = result
        return data["energy_floor"]+data["slack"]-slack,table

    def virial_slack(self,box,profile,sign):
        require(self.mixtures is None and sign in (-1,1),"virial localizer needs physical distances")
        by_box = dict(zip(sorted(set(box)),profile,strict=True))
        poly = defaultdict(F)
        for e,(lo,hi) in enumerate(box):
            b,a = map(F,by_box[lo,hi])
            code = moment_code((e,))
            poly[0] += virial_majorant(lo,hi,b,a,sign)
            poly[code] += b
            poly[2*code] += a
        return {k:c for k,c in poly.items() if c}

    def principal_kernel(self,kind,slots,box,ids,ny):
        import numpy as np
        from scipy.sparse import csr_matrix
        rr,cc,values=[],[],[]
        slots = [(v,-1) if isinstance(v,int) else v for v in slots]
        labels = [[[list(slot),1]] for slot in slots]
        row = 0
        for i,(first,e) in enumerate(slots):
            for j,(second,f) in enumerate(slots[:i+1]):
                shift = self.harmonic_offset(e)+self.harmonic_offset(f)
                scale = -(1 if i==j else np.sqrt(2))/self.harmonic_scaling(kind)
                for k,v in self.harmonic_kernel(box,kind,first,second).items():
                    rr.append(row)
                    cc.append(ids[k+shift])
                    values.append(scale*v)
                row += 1
        yield labels,np.ones(len(slots)),csr_matrix((values,(rr,cc)),shape=(row,ny))

    def energy_profiles(self,box):
        profiles = []
        for focus in (F(1),F(9,8)):
            profile = []
            for lo,hi in sorted(set(box)):
                q = min(hi,max(lo,focus))
                rows = sampled_quadratics(lo,hi)
                if lo>2 and hi>lo:
                    left = POTENTIAL.energy_interval(Interval.rational(lo)).bounds()[0]
                    right = POTENTIAL.energy_interval(Interval.rational(hi)).bounds()[0]
                    slope = F(round((right-left)/(hi-lo)*4096),4096)
                    profile.append((str(slope),"0"))
                elif hi<1 or not rows:
                    profile.append(("0","0"))
                else:
                    best = max(rows,key=lambda r:F(r[0])+F(r[1])*q+F(r[2])*q*q)
                    profile.append((best[1],best[2]))
            profile = tuple(profile)
            if profile not in profiles:
                profiles.append(profile)
        return profiles

    def subtract_square(self, box, block, ids, degree, denom, scale, monomials, residual, ceiling=None):
        req = require
        kind=block["kind"]
        basis,factors=block["basis"],block["factors"]
        local = None
        extra = set()
        if kind=="edge_local":
            e = block["edge"]
            req(type(e) is int and 0<=e<self.m,"invalid localizing edge")
            k = moment_code((e,))
            local = {k:1,2*k:-1}
            extra = {"edge"}
        if kind in ("energy_local","star_energy_local","fragment_energy_local"):
            profile = tuple(tuple(cs) for cs in block["profile"])
            local = self.energy_slack(box,profile,ceiling,block["vertex"] if kind!="energy_local" else None,
                                      induced_floor=kind=="fragment_energy_local")
            extra = {"profile","vertex"} if kind!="energy_local" else {"profile"}
        if kind=="order_local":
            local = self.ordered_difference(box,*block["pair"])
            extra = {"pair"}
        if kind in ("mean_lower","mean_upper","mean_window"):
            local = self.mean_polynomial(box,kind)
        if kind in ("rank_distance_local","weighted_rank_local"):
            local = self.rank_distance_polynomial(box,block["cut"])
            extra = {"cut"}
        if kind=="centered_rank_local":
            local = self.centered_rank_polynomial(box,block["cut"])
            extra = {"cut"}
        if kind=="rank_trace_tangent":
            local = self.centered_rank_polynomial(box,block["cut"],block["pivot"])
            extra = {"cut","pivot"}
        if kind=="virial_local":
            local = self.virial_slack(box,block["profile"],block["sign"])
            extra = {"sign","profile"}
        kernel_kind = kind
        if kind in ("star_tensor","fragment_tensor"):
            req(ceiling is not None,"localized angular Gram requires an energy sublevel")
            kernel_kind = (kind,(block["vertex"],tuple(tuple(cs) for cs in block["profile"]),ceiling))
            extra = {"vertex","profile"}
        if kind=="plane_tensor":
            axis = block["axis"]
            req(type(axis) is int and 0<=axis<self.m,"invalid transverse axis")
            kernel_kind = (kind,axis)
            extra = {"axis"}
        scalar = kind=="scalar" or local is not None
        req(set(block)=={"kind","basis","factors"}|extra and (local is not None or kind in ("scalar","tensor","center","harmonic4","area","volume","direction","harmonic3","plane_tensor","star_tensor","fragment_tensor")) and
            all(len(f)==len(basis) and all(type(v) is int for v in f) for f in factors),
            "invalid colored square factors")
        for polynomial in basis:
            for label,v in polynomial:
                req(type(v) is int,"invalid square coefficient")
                if scalar:
                    req(local is None or label==0 or label in {moment_code((i,)) for i in range(self.m)}, "nonlinear localizing basis")
                    req(type(label) is int and label in monomials,"invalid colored scalar basis")
                else:
                    size = self.n if kind in ("center","plane_tensor") else comb(self.n-1,2) if kind=="area" else comb(self.n-1,3) if kind=="volume" else self.m
                    req(len(label)==2 and all(type(i) is int for i in label) and
                        0<=label[0]<size and -1<=label[1]<(2*self.m if degree==6 else self.m) and
                        (kind not in ("harmonic3","harmonic4","volume","plane_tensor","star_tensor","fragment_tensor") or label[1]==-1) and
                        (kind!="area" or label[1]<self.m),"invalid physical Gram basis")
        divisor=1 if scalar else self.harmonic_scaling(kernel_kind)
        factor=denom//(scale**2*divisor)
        for i,first in enumerate(basis):
            for j,second in enumerate(basis[:i+1]):
                weight=sum(f[i]*f[j] for f in factors)*(1+(i!=j))*factor
                if not weight:
                    continue
                for l,v in first:
                    for m,w in second:
                        coeff=weight*v*w
                        if local is not None:
                            for k,vv in local.items():
                                residual[ids[l+m+k]] -= coeff*vv
                        elif scalar:
                            residual[ids[l+m]]-=coeff
                        else:
                            offset=self.harmonic_offset(l[1])+self.harmonic_offset(m[1])
                            for k,t in self.harmonic_kernel(box,kernel_kind,l[0],m[0]).items():
                                residual[ids[k+offset]]-=coeff*t

    def construct_colored_moment(self,inst,support,*,extended=False,seconds=30,backend="clarabel",template=None,normalization=None,localize=False,compact=False,bands=None,spherical=False,forces=False,exterior=False,angular=False,covariance=False,contacts=False,spectral=False,sparse_sextic=False,planes=False,dilations=False,mixed_minors=False,energy_tensors=False,virial_localizers=False,geometric_splits=False,dense_grid=False,sparse_template=False,sparse_box_cuts=False,normal_volume_forces=False,clique_minors=False,elastic=False,stretch_counts=False,joint_radial=False,rank_distances=False):
        import clarabel
        import numpy as np
        from scipy.linalg import qr
        from scipy.sparse import csr_matrix,csc_matrix,eye,hstack,vstack
        mask=self.mask
        orbits=self.edge_orbits()
        physical = colored_support(support)
        box = colored_support(normalization) if normalization is not None else physical
        bounds = {e:((physical[e][0]-box[e][0])/(box[e][1]-box[e][0]),
                     (physical[e][1]-box[e][0])/(box[e][1]-box[e][0]))
                  for e in self.fixed} if normalization is not None else {}
        extended = extended or sparse_sextic
        ids,reps=self.moment_orbits(mask,6 if extended else 4)
        mons=[a for k in range(3) for a in combinations_with_replacement(range(self.m),k)]
        if extended and not sparse_sextic:
            mons += [a for a in combinations_with_replacement(range(self.m),3) if mask == 0 or len(set(a))<=2]
        reduced = sparse_template or (not template and (sparse_sextic or not extended and (compact or len(reps)>(2300 if self.n==8 else 4800))))
        exterior_blocks = []
        spectral_bases = []
        mixed_columns = defaultdict(list)
        clique_polys = {}
        clique_codes = []
        if reduced:
            # Keep all single-edge and two-edge moments. Add the remaining
            # mixed monomials only where an actual rank or harmonic row needs them.
            mons = [()]+[(e,) for e in range(self.m)]+[(e,e) for e in range(self.m)]
            if sparse_sextic:
                mons.extend((e,e,e) for e in range(self.m))
        active = {ids[moment_code(a)+moment_code(b)] for i,a in enumerate(mons) for b in mons[:i+1]}
        mean_polys = {}
        if self.mean_cell is not None:
            e = self.mean_cell[0][0]
            for kind in ("mean_lower","mean_upper","mean_window"):
                poly = self.mean_polynomial(box,kind)
                active.update(ids[k+j*moment_code((e,))] for k in poly for j in range(3))
                mean_polys[kind] = poly
        signed_volume = self.signed_volume_product(box) if self.face_sign is not None else {}
        active.update(ids[k] for k in signed_volume)
        height_products = self.height_volume_products(box)
        for poly in height_products.values():
            active.update(ids[k] for k in poly)
        normal_polys = []
        if normal_volume_forces:
            require(inst.is_stationary and self.marked_face is not None and len(self.marked_face)==3,
                    "normal volume forces require a stationary signed height partition")
            face,positive,negative = self.marked_face
            for params in product(range(self.n),sorted((*positive,*negative)),(-1,1),(0,1)):
                poly = self.normal_volume_row(box,*params)
                active.update(ids[k] for k in poly)
                normal_polys.append((params,poly))
        if reduced:
            pairs = census.edges(self.n)
            def weak_count(vertices):
                return sum(mask>>pairs.index(p)&1 for p in combinations(sorted(vertices),2))
            minors = sorted(combinations(range(1,self.n),4),key=lambda a:weak_count((0,*a)))
            chosen_minors = list(dict.fromkeys([*minors[:3],*minors[-2:]]))
            if clique_minors:
                seen_cliques = set()
                for vertices in sorted(combinations(range(1,self.n),5),
                                       key=lambda vs:(weak_count(vs),sum(box[pairs.index(p)][1]-box[pairs.index(p)][0]
                                                                      for p in combinations(vs,2)))):
                    edges = tuple(pairs.index(p) for p in combinations(vertices,2))
                    signature = min(tuple(sorted(g[e] for e in edges)) for g in self.group())
                    if signature in seen_cliques:
                        continue
                    seen_cliques.add(signature)
                    anchor,*others = vertices
                    poly = self.colored_minor(box,tuple(others),tuple(others),anchor)
                    clique_polys[vertices] = poly
                    active.update(ids[m] for m in poly)
                    if len(clique_polys)==1:
                        clique_codes = [moment_code(t) for d in range(3) for t in combinations_with_replacement(edges,d)]
                        active.update(ids[a+b] for j,a in enumerate(clique_codes) for b in clique_codes[:j+1])
                    if len(clique_polys)==4:
                        break
            tetra = min(combinations(range(self.n),4),key=weak_count)
            harmonic_slots = [pairs.index(p) for p in combinations(tetra,2)]
            def incident_slack(vertex):
                strong = sum(not (mask>>e&1) for e,p in enumerate(pairs) if vertex in p)
                previous = LOWER[self.n-1]
                if self.fragment_bounds is not None:
                    kept = [i for i in range(self.n) if i!=vertex]
                    bits = sum((mask>>pairs.index(p)&1)<<j for j,p in enumerate(combinations(kept,2)))
                    value = self.fragment_bounds[self.n-1,census.canonical(self.n-1,bits)[0]]
                    if value is not None:
                        previous = max(previous,value)
                return inst.U-previous+strong+TAU*(self.n-1-strong)
            center = min(range(self.n),key=incident_slack)
            radial = [e for e,pair in enumerate(pairs) if center in pair]
            if energy_tensors:
                require(localize and self.mixtures is None,"energy tensor needs a physical sublevel")
                name = "fragment_tensor" if self.fragment_bounds is not None else "star_tensor"
                for profile in self.energy_profiles(box):
                    kind = (name,(center,profile,inst.U))
                    exterior_blocks.append((kind,radial))
                    for i,j in combinations_with_replacement(radial,2):
                        active.update(ids[m] for m in self.harmonic_kernel(box,kind,i,j))
            strong_first = sorted(radial,key=lambda e:(mask>>e&1,box[e][1]-box[e][0]))
            local_vertices = sorted({center,*(v for e in strong_first[:4] for v in pairs[e])})
            local_edges = [pairs.index(p) for p in combinations(local_vertices,2)]
            local_codes = [moment_code(a) for k in range(3) for a in combinations_with_replacement(local_edges,k)]
            if sparse_sextic:
                local_codes.extend(3*moment_code((e,)) for e in local_edges)
            active.update(ids[a+b] for j,a in enumerate(local_codes) for b in local_codes[:j+1])
            if spectral:
                spectral_bases = [[moment_code(a) for a in mons],local_codes]
                selections = [minors[0],minors[-1]]
                selections.append(max(minors,key=lambda m:min(len(set(m)-set(s)) for s in selections)))
                for vertices in dict.fromkeys(selections):
                    edges = [pairs.index(p) for p in combinations((0,*vertices),2)]
                    codes = [moment_code(a) for k in range(3) for a in combinations_with_replacement(edges,k)]
                    if codes not in spectral_bases:
                        spectral_bases.append(codes)
                    if vertices not in chosen_minors:
                        chosen_minors.append(vertices)
                    active.update(ids[a+b] for j,a in enumerate(codes) for b in codes[:j+1])
            if center==0:
                candidate = tuple(v for v in local_vertices if v)
                if candidate not in chosen_minors:
                    chosen_minors.append(candidate)
            radial_tensor = [(e,power) for e in radial for power in ((-1,e,e+self.m) if sparse_sextic else (-1,e))]
            for j,(i,e) in enumerate(radial_tensor):
                for k,f in radial_tensor[:j+1]:
                    shift = self.harmonic_offset(e)+self.harmonic_offset(f)
                    active.update(ids[mon+shift] for mon in self.harmonic_kernel(box,"tensor",i,k))
            for i,j in combinations_with_replacement(radial,2):
                active.update(ids[k] for k in self.harmonic_kernel(box,"harmonic4",i,j))
            minor_offsets = {}
            if mixed_minors:
                anchor_edges = [pairs.index((0,v)) for v in range(1,self.n)]
                vertex_actions = [(0,*(pairs[p[e]][1] for e in anchor_edges)) for p in self.group()
                                  if all(pairs[p[e]][0]==0 for e in anchor_edges)]
                found = set()
                for overlap in (4,3,2):
                    count = 0
                    for rows,cols in combinations_with_replacement(minors,2):
                        if len(set(rows).intersection(cols))!=overlap or (rows,cols) in found:
                            continue
                        for p in vertex_actions:
                            r,c = (tuple(sorted(p[i] for i in part)) for part in (rows,cols))
                            found.update(((r,c),(c,r)))
                        mixed_columns[rows].append(cols)
                        active.update(ids[k] for k in self.colored_minor(box,rows,cols))
                        count += 1
                        if count==12:
                            break
            for rows in chosen_minors:
                offsets = [()]
                if sparse_sextic:
                    local_pairs = sorted((pairs.index(p) for p in combinations((0,*rows),2)),
                                         key=lambda e:(mask>>e&1,box[e][1]-box[e][0]))
                    for edge in (local_pairs[0],local_pairs[-1]):
                        offsets.extend(((edge,),(edge,edge)))
                minor_offsets[rows] = offsets
                for x in offsets:
                    active.update(ids[k+moment_code(x)] for k in self.colored_minor(box,rows,rows))
            for i,j in combinations_with_replacement(harmonic_slots,2):
                active.update(ids[k] for k in self.harmonic_kernel(box,"harmonic4",i,j))
            if forces:
                for e,vi in enumerate(pairs):
                    for f,vj in enumerate(pairs):
                        if set(vi).intersection(vj):
                            active.add(ids[3*moment_code((e,))+moment_code((f,))])
            if exterior:
                exterior_blocks.append(("area",list(range(comb(self.n-1,2)))))
                volumes = list(combinations(range(1,self.n),3))
                chosen = sorted(range(len(volumes)),key=lambda i:weak_count((0,*volumes[i])))
                for start in range(0,len(chosen),8):
                    slots = chosen[start:start+8]
                    exterior_blocks.append(("volume",slots))
                    for i,j in combinations_with_replacement(slots,2):
                        active.update(ids[m] for m in self.harmonic_kernel(box,"volume",i,j))
            if angular:
                seen_stars = set()
                for v in range(self.n):
                    star = tuple(e for e,p in enumerate(pairs) if v in p)
                    canonical = min(tuple(sorted(g[e] for e in star)) for g in self.group())
                    if canonical in seen_stars:
                        continue
                    seen_stars.add(canonical)
                    lifted = [(e,power) for e in star for power in (-1,e)]
                    for kind,slots in (("direction",lifted),("tensor",lifted),
                                       ("harmonic3",[(e,-1) for e in star]),("harmonic4",[(e,-1) for e in star])):
                        exterior_blocks.append((kind,slots))
                        for (i,e),(j,f) in combinations_with_replacement(slots,2):
                            shift = self.harmonic_offset(e)+self.harmonic_offset(f)
                            active.update(ids[m+shift] for m in self.harmonic_kernel(box,kind,i,j))
            if planes:
                def common_strong(e):
                    a,b = pairs[e]
                    return sum(all(not (mask>>pairs.index(tuple(sorted((i,j))))&1) for i in (a,b))
                               for j in range(self.n) if j not in (a,b))
                priority = sorted((o[0] for o in orbits),key=lambda e:(-common_strong(e),-len(next(o for o in orbits if e in o)),e))
                axes = [e for e in priority if mask>>e&1][:2]+[e for e in priority if not(mask>>e&1)][:1]
                for e in axes:
                    vertices = [i for i in range(self.n) if i not in pairs[e]]
                    kind = ("plane_tensor",e)
                    exterior_blocks.append((kind,vertices))
                    for i,j in combinations_with_replacement(vertices,2):
                        active.update(ids[m] for m in self.harmonic_kernel(box,kind,i,j))
            for index in list(active):
                a = reps[index]
                for d in range(len(a)):
                    active.update(ids[moment_code(x)] for x in combinations(a,d))
        active = sorted(active)
        columns={k:i for i,k in enumerate(active)}
        ny=len(active)
        basis_ids={k:columns[i] for k,i in ids.items() if i in columns}
        sparse_box_cuts = sparse_box_cuts and reduced and ny>1800
        grid=np.linspace(0,1,257 if dense_grid else 65 if sparse_box_cuts else 129 if forces or self.fragment_profiles else 65)
        mixtures = self.mixtures or [[(False,len(o),*physical[o[0]])] for o in orbits]
        # DSDP has no infeasibility-ray interface here. Allow a bounded
        # localizer slack in the proposal, penalize it, and set it to zero
        # on every physical configuration in exact replay.
        proposal_slack = backend=="dsdp" and localize
        grid_end = ny+len(grid)*sum(map(len,mixtures))
        force_products = {}
        product_reps = []
        if forces:
            pairs = census.edges(self.n)
            for e,p in enumerate(pairs):
                for f,q in enumerate(pairs):
                    if e==f or p[0] not in q and p[1] not in q or (e,f) in force_products:
                        continue
                    slot = grid_end+2*len(product_reps)
                    product_reps.append((e,f))
                    for perm in self.group():
                        force_products[perm[e],perm[f]] = slot
        n=grid_end+2*len(product_reps)+int(proposal_slack)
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
        offsets = [0]
        indices, coefficients = [], []
        seen=set()
        for idx in active:
            a=reps[idx]
            for bits in range(1<<len(a)):
                if len(a)>4 and 1<bits.bit_count()<len(a)-1:
                    continue
                if sparse_box_cuts and len(set(a))>=3 and 0<bits.bit_count()<len(a)-1:
                    continue
                pos=tuple(e for i,e in enumerate(a) if bits>>i&1)
                neg=tuple(e for i,e in enumerate(a) if not bits>>i&1)
                row=vector(bounded_box_product(pos,neg,bounds))
                if not row:
                    continue
                mark=tuple(sorted(row.items()))
                if mark not in seen:
                    seen.add(mark)
                    for column,value in mark:
                        indices.append(column)
                        coefficients.append(-float(value))
                    offsets.append(len(indices))
                    boxes.append((pos,neg))
        # Keep the box rows first so archived dual weights retain their row order.
        box_matrix = csr_matrix((coefficients,indices,offsets),shape=(len(boxes),n))
        del coefficients,indices,offsets
        def next_inequality_row():
            return box_matrix.shape[0] + len(A)

        # The anchor Gram of the differences from vertex zero has rank at most three.
        # Rank equations can be multiplied by arbitrary distance monomials.
        seen.clear()
        representatives=list(combinations(range(1,self.n),4))
        if mask == 0:
            representatives = [a for a in [(1,2,3,4),(1,2,3,5),(1,2,5,6),(1,5,6,7)] if max(a)<self.n]
        if reduced:
            representatives = list(dict.fromkeys([*chosen_minors,*mixed_columns]))
        for i,rows in enumerate(representatives):
            columns_to_use = (list(dict.fromkeys(([rows] if rows in chosen_minors else [])+mixed_columns[rows]))
                              if reduced else [representatives[0]] if mask == 0 else representatives[:i+1])
            for cols in columns_to_use:
                poly=self.colored_minor(box,rows,cols)
                offsets=[()]
                if sparse_sextic:
                    offsets = minor_offsets.get(rows,[()]) if cols==rows else [()]
                elif extended:
                    offsets.extend((e,) for e in range(self.m))
                    offsets.extend(combinations_with_replacement(range(self.m),2) if mask == 0 else
                                   ((e,e) for e in range(self.m)))
                for x in offsets:
                    row=vector(poly,moment_code(x))
                    if not row:
                        continue
                    norm=max(abs(c) for c in row.values())
                    mark=tuple(sorted((i,round(c/norm,10)) for i,c in row.items()))
                    if mark not in seen:
                        seen.add(mark)
                        ranks.append((rows,cols,x,norm))
                        E.append(sparse({i:c/norm for i,c in row.items()}))
        for vertices,poly in clique_polys.items():
            row = vector(poly)
            if row:
                norm = max(abs(c) for c in row.values())
                ranks.append((vertices,None,(),norm))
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
        if proposal_slack:
            obj[-1] = 512
        degree=6 if extended else 4
        sections = []
        radial_samples = []
        normalizations = []
        column = ny
        for orbit, mixture in zip(orbits, mixtures, strict=True):
            e = orbit[0]
            lo, hi = box[e]
            moment_rows = [np.zeros(n) for _ in range(degree+1)]
            for k, row in enumerate(moment_rows):
                row[basis_ids[k*moment_code([e])]] = 1
            blocks_in_orbit = []
            for index, (_, count, a, b) in enumerate(mixture):
                segment = slice(column, column+len(grid))
                column += len(grid)
                blocks_in_orbit.append(segment)
                radial_grid = float(a)+float(b-a)*grid
                if bands is not None:
                    intervals = bands[e]
                    require(self.mixtures is None and intervals and all(bands[f]==intervals for f in orbit),
                            "noninvariant marginal bands")
                    ends = np.array([(float(l),float(h)) for l,h in intervals])
                    lengths = ends[:,1]-ends[:,0]
                    cumulative = np.r_[0.,np.cumsum(lengths)]
                    positions = grid*cumulative[-1]
                    indices = np.searchsorted(cumulative[1:-1],positions,side="right")
                    radial_grid = ends[indices,0]+positions-cumulative[indices]
                x = (radial_grid-float(lo))/float(hi-lo)
                for k,row in enumerate(moment_rows):
                    row[segment] = -(count/len(orbit))*x**k
                rad = np.sqrt(radial_grid)
                radial_samples.append((radial_grid,x))
                u = np.exp(float(RHO)*(1-rad))
                obj[segment] = count*(u*u-2*u)
                vir[segment] = count*rad*u*(u-1)
                if index:
                    row = np.zeros(n)
                    row[segment] = 1
                    normalizations.append(csr_matrix(row))
            sections.append(blocks_in_orbit)
            E.extend(csr_matrix(row) for row in moment_rows)
        kernels = []
        if spherical:
            seen = set()
            for frequency in ("7/2","4","9/2","5","11/2","6"):
                for size in range(5,self.n+1):
                    for vertices in combinations(range(self.n),size):
                        kernel = self.spherical_row(box,frequency,vertices)
                        row = vector(kernel)
                        mark = tuple(sorted(row.items()))
                        if mark not in seen:
                            seen.add(mark)
                            A.append(-sparse(row))
                            kernels.append([frequency,list(vertices)])
        projections = []
        if forces:
            require(inst.is_stationary and self.mixtures is None and normalization is None,"invalid force proposal")
            force_fit = {}
            for lo,hi in sorted(set(box)):
                x = np.linspace(0,1,65)
                if bands is not None:
                    intervals = {(max(lo,a),min(hi,b)) for e,q in enumerate(box) if q==(lo,hi)
                                 for a,b in bands[e] if max(lo,a)<=min(hi,b)}
                    active_x = np.unique(np.concatenate([
                        np.linspace(float((a-lo)/(hi-lo)),float((b-lo)/(hi-lo)),65)
                        for a,b in sorted(intervals)]))
                    if len(active_x)>=4:
                        x = active_x
                r = np.sqrt(float(lo)+float(hi-lo)*x)
                u = np.exp(float(RHO)*(1-r))
                coeffs = np.polynomial.polynomial.polyfit(x,u*(u-1)/r,3)
                force_fit[lo,hi] = tuple(F(round(c*(1<<20)),1<<20) for c in coeffs)
            max_residual = 1+max(float(max(map(abs,POTENTIAL.gamma_interval(Interval.rational(*q)).bounds()))
                                       +sum(map(abs,coeffs))) for q,coeffs in force_fit.items())
            lookup = {p:e for e,p in enumerate(census.edges(self.n))}
            def axis(a,b):
                return lookup[min(a,b),max(a,b)]
            for i,k in permutations(range(self.n),2):
                for sign in (-1,1):
                    poly,channels = self.force_projection(box,force_fit,i,k,sign)
                    row = np.zeros(n)
                    for col,v in vector(poly).items():
                        row[col] = float(v)
                    for orbit,segments,(q,x) in zip(orbits,sections,radial_samples,strict=True):
                        tau,force = (sum(channels.get(e,(0,0,0))[j] for e in orbit) for j in range(2))
                        segment, = segments
                        r = np.sqrt(q)
                        u = np.exp(float(RHO)*(1-r))
                        g = u*(u-1)/r
                        row[segment] = float(tau)*q*g+float(force)*g
                    for j in range(self.n):
                        if j not in (i,k):
                            e = axis(i,j)
                            for f,weight in ((axis(i,k),sign),(axis(j,k),-sign)):
                                col = force_products[e,f]
                                c = weight*max_residual*float(box[f][1]-box[f][0])/2
                                row[col] += c
                                row[col+1] -= c
                    A.append(csr_matrix(row))
                    projections.append([i,k,sign])
            # Opposite parts of E[(gamma_e-p_e)*(q_f-mid_f)/radius_f]
            # share a single absolute-error budget across all force projections.
            samples = {e:(segments[0],q,x) for orbit,segments,(q,x) in zip(orbits,sections,radial_samples,strict=True)
                       for e in orbit}
            for e,f in product_reps:
                segment,q,x = samples[e]
                r = np.sqrt(q)
                u = np.exp(float(RHO)*(1-r))
                fit = np.polynomial.polynomial.polyval(x,list(map(float,force_fit[box[e]])))
                row = np.zeros(n)
                col = force_products[e,f]
                row[col:col+2] = max_residual
                row[segment] = -np.abs(u*(u-1)/r-fit)
                A.append(csr_matrix(row))
        profile_rows = 0
        shape = max((len(p) for p in (self.fragment_profiles or {}).values()),default=2)
        profile_geometry = {2:False,3:True,4:"projected",5:"radial_quartic"}[shape]
        for poly,energy in self.induced_profiles(box,profile_geometry) if self.fragment_profiles else ():
            row = np.zeros(n)
            for col,value in vector(poly).items():
                row[col] = float(value)
            for orbit,segments in zip(orbits,sections,strict=True):
                segment, = segments
                row[segment] = -float(sum(energy.get(e,0) for e in orbit)/F(len(orbit)))*obj[segment]
            A.append(csr_matrix(row))
            profile_rows += 1
        budget_index = None
        if self.prior_budget is not None:
            slack,costs = self.prior_budget
            row = np.zeros(n)
            row[basis_ids[0]] = -float(slack)
            for orbit,segments,(q,_) in zip(orbits,sections,radial_samples,strict=True):
                segment, = segments
                lo,hi,values = costs[orbit[0]]
                indices = np.clip(((q-float(lo))*len(values)/float(hi-lo)).astype(int),0,len(values)-1)
                row[segment] = len(orbit)*np.asarray(values,dtype=float)[indices]/BUDGET_UNIT
            budget_index = next_inequality_row()
            A.append(csr_matrix(row))
        geometry_indices = []
        energy_budget_indices = []
        geometries = () if self.geometry_budget is None else (self.geometry_budget,*self.geometry_budget.get("ancestors",()))
        for index,data in enumerate(geometries):
            row = np.zeros(n)
            row[basis_ids[0]] = -float(data["slack"])
            for col,c in vector(self.inherited_geometry(box,index)).items():
                row[col] += float(c)
            for orbit,segments,(q,_) in zip(orbits,sections,radial_samples,strict=True):
                segment, = segments
                lo,hi,values = data["table"][orbit[0]]
                indices = np.clip(((q-float(lo))*len(values)/float(hi-lo)).astype(int),0,len(values)-1)
                row[segment] = len(orbit)*np.asarray(values,dtype=float)[indices]/BUDGET_UNIT
            geometry_norm = max(1.,float(np.max(np.abs(row))))
            geometry_indices.append((next_inequality_row(),geometry_norm))
            A.append(csr_matrix(row/geometry_norm))
            if "energy_floor" in data and self.edge_objective is None and self.mixtures is None:
                # The source dual also bounds the actual objective from below.
                # Its radial and geometric terms need not be used only as an energy cap.
                minorant = row.copy()
                minorant[basis_ids[0]] += float(data["energy_floor"]+data["slack"])
                for segments in sections:
                    segment, = segments
                    minorant[segment] -= obj[segment]
                norm = max(1.,float(np.max(np.abs(minorant))))
                energy_budget_indices.append((index,True,next_inequality_row(),norm))
                A.append(csr_matrix(minorant/norm))
                if data.get("scalar_tangents"):
                    for rule in ("center","radial"):
                        tangent = minorant.copy()
                        for col,c in vector(self.inherited_scalar_tangent(box,index,rule)).items():
                            tangent[col] += float(c)
                        norm = max(1.,float(np.max(np.abs(tangent))))
                        energy_budget_indices.append((index,rule,next_inequality_row(),norm))
                        A.append(csr_matrix(tangent/norm))
                        if data.get("center_tangents"):
                            for col,c in vector(self.inherited_center_tangent(box,index,rule)).items():
                                tangent[col] += float(c)
                            norm = max(1.,float(np.max(np.abs(tangent))))
                            energy_budget_indices.append((index,rule+"_gram",next_inequality_row(),norm))
                            A.append(csr_matrix(tangent/norm))
        contact_start = next_inequality_row()
        contact_mode = "both" if contacts else "stretch"
        contacts = self.contact_rows(inst,box) if contacts else ()
        if stretch_counts:
            contacts = (*contacts,*self.stretch_rows(inst,box))
        for near,counts,hits in contacts:
            row = np.zeros(n)
            row[basis_ids[0]] = hits
            for orbit,count,segments,(q,_) in zip(orbits,counts,sections,radial_samples,strict=True):
                segment, = segments
                a,b = near[mask>>orbit[0]&1]
                row[segment] = -count*((q<float(a))|(q>float(b)))
            A.append(csr_matrix(row))
        cover_indices = []
        parent_cuts = self.n==N
        use_cap = parent_cuts or localize and self.n<N
        for j,(counts,costs,cut,floor,drop) in enumerate(self.maximum_cover_rows(box,enhanced=True,integral=use_cap,
                                                                                overlap="packing" if use_cap else False,ceiling=inst.U)):
            row = np.zeros(n)
            row[basis_ids[0]] = float(floor)
            for group,count,cost,segments,(q,_) in zip(orbits,counts,costs,sections,radial_samples,strict=True):
                segment, = segments
                row[segment] = -count*obj[segment]/len(group)-float(drop)*cost*(q>float(cut))
            norm = max(1.,float(np.max(np.abs(row))))
            cover_indices.append((j,next_inequality_row(),norm))
            A.append(csr_matrix(row/norm))
        step_indices = []
        for j,(counts,channels,floor) in enumerate(self.maximum_cover_rows(box,enhanced=True,steps=True)):
            row = np.zeros(n)
            row[basis_ids[0]] = float(floor)
            for k,(group,segments,(q,_)) in enumerate(zip(orbits,sections,radial_samples,strict=True)):
                segment, = segments
                row[segment] = -counts[k]*obj[segment]/len(group)
                for costs,cut,drop in channels:
                    row[segment] -= float(drop)*costs[k]*(q>float(cut))
            norm = max(1.,float(np.max(np.abs(row))))
            step_indices.append((j,next_inequality_row(),norm))
            A.append(csr_matrix(row/norm))
        histogram_indices = []
        for size,frontiers in ((5,self.five_frontiers),(6,self.six_frontiers)):
            if not frontiers or not self.weighted_rank or normalization is not None or self.edge_objective is not None or self.mixtures is not None:
                continue
            occurrences = self.fragment_histogram_counts(size)
            cuts = set(self.histogram_cuts[size])
            for index,(cap,leaves,_) in enumerate(frontiers):
                for shape in reference_fragment_histograms(cap,tuple(leaves),size):
                    cuts.update((index,k,shape) for k in range(len(occurrences)))
            for index,k,shape in sorted(cuts):
                cap,leaves,base_floor = frontiers[index]
                row = np.zeros(n)
                row[basis_ids[0]] = float(fragment_histogram_floor(cap,leaves,shape,max(LOWER[size],base_floor) if size==6 else None))
                for count,orbit,segments,(q,_) in zip(occurrences[k],orbits,sections,radial_samples,strict=True):
                    segment, = segments
                    low = np.clip(np.ceil(q*16-1.e-9).astype(int)-1,0,39)
                    high = np.clip(np.floor(q*16+1.e-9).astype(int),0,39)
                    prices = np.maximum(np.asarray(shape)[low],np.asarray(shape)[high])/4096
                    row[segment] = -count*(obj[segment]/len(orbit)+prices)
                norm = max(1.,float(np.max(np.abs(row))))
                histogram_indices.append((size,index,k,shape,next_inequality_row(),norm))
                A.append(csr_matrix(row/norm))
        gradient_indices = []
        if self.use_fragment_gradients:
            for j,(counts,floor,weights) in enumerate(self.fragment_gradient_rows(inst,box)):
                row = np.zeros(n)
                row[basis_ids[0]] = float(floor)
                for group,count,weight,segments,(q,_) in zip(orbits,counts,weights,sections,radial_samples,strict=True):
                    segment, = segments
                    u = np.exp(float(RHO)*(1-np.sqrt(q)))
                    row[segment] = -count*obj[segment]/len(group)+float(weight)*(2*float(RHO)*u*(1-u))**2
                norm = max(1.,float(np.max(np.abs(row))))
                gradient_indices.append((j,next_inequality_row(),norm))
                A.append(csr_matrix(row/norm))
        dilation_start = next_inequality_row()
        dilation_keys = []
        if dilations:
            require(self.mixtures is None and normalization is None,"dilated subset proposal needs pure colors")
            subsets_by_size = self.dilation_rows()
            for t in (F(15,16),F(31,32),F(33,32),F(17,16)):
                curves = []
                for q,_ in radial_samples:
                    u = np.exp(float(RHO)*(1-float(t)*np.sqrt(q)))
                    curves.append(u*(u-2))
                for i,(counts,floor) in enumerate(subsets_by_size):
                    row = np.zeros(n)
                    row[basis_ids[0]] = float(floor)
                    for count,segments,curve in zip(counts,sections,curves,strict=True):
                        segment, = segments
                        row[segment] = -count*curve
                    A.append(csr_matrix(row))
                    dilation_keys.append((str(t),i))
        if signed_volume:
            sign_index = next_inequality_row()
            sign_row = vector(signed_volume)
            sign_norm = max(map(abs,sign_row.values()),default=1)
            A.append(-sparse({i:v/sign_norm for i,v in sign_row.items()}))
            signed_boxes = []
            if extended:
                seen_signs = set()
                for length in (1,2):
                    for axes in combinations_with_replacement(range(self.m),length):
                        for sides in product((0,1),repeat=length):
                            pos = [e for e,s in zip(axes,sides) if s]
                            neg = [e for e,s in zip(axes,sides) if not s]
                            poly = polynomial_product(signed_volume,moment_box_product(pos,neg))
                            row = vector(poly)
                            if not row or (mark:=tuple(sorted(row.items()))) in seen_signs:
                                continue
                            seen_signs.add(mark)
                            norm = max(map(abs,row.values()))
                            A.append(-sparse({i:v/norm for i,v in row.items()}))
                            signed_boxes.append((pos,neg,norm))
        height_rows = []
        for pair,poly in height_products.items():
            row = vector(poly)
            if row:
                norm = max(map(abs,row.values()))
                height_rows.append((pair,next_inequality_row(),norm))
                A.append(-sparse({i:v/norm for i,v in row.items()}))
        normal_rows = []
        seen_normals = set()
        for params,poly in normal_polys:
            row = vector(poly)
            if row and (signature:=tuple(sorted(row.items()))) not in seen_normals:
                seen_normals.add(signature)
                norm = max(map(abs,row.values()))
                normal_rows.append((params,next_inequality_row(),norm))
                A.append(-sparse({i:v/norm for i,v in row.items()}))
        subsets=self.colored_subsets()
        for counts,floor in subsets:
            row=np.zeros(n)
            row[0]=float(floor)
            for orbit,count,segments in zip(orbits,counts,sections,strict=True):
                for segment in segments:
                    row[segment]=-count*obj[segment]/len(orbit)
            A.append(csr_matrix(row))
        first_normalization = len(E)
        E.extend(normalizations)
        ray_offset = next_inequality_row()
        rays = []
        if template:
            require(template["degree"]==(6 if extended else 4) and template["mask"]==mask,
                    "moment template has a different basis")
            scale0 = template["scale"]
            denom0 = scale0**2*self.n**2*16*4096**4
            valid = ({moment_code(m) for k in range(3) for m in combinations_with_replacement(range(self.m),k)}
                     if sparse_template else {moment_code(m) for m in mons})
            # Every previously recovered Gram factor is a valid polynomial
            # square on the new box. Group rays by magnitude to keep the LP small.
            for block in template["squares"]:
                if sparse_template and block["kind"] not in ("scalar","tensor","center","harmonic4","area",
                                                              "volume","direction","harmonic3","edge_local"):
                    continue
                groups = defaultdict(list)
                for f in block["factors"]:
                    norm = max(map(abs,f),default=0)
                    if norm:
                        groups[0 if sparse_template else norm.bit_length()//4].append(f)
                for factors in groups.values():
                    ray = dict(block,factors=factors)
                    coefficients = [0]*len(reps)
                    self.subtract_square(box,ray,ids,degree,denom0,scale0,valid,coefficients,inst.U if localize else None)
                    magnitude = max(map(abs,coefficients),default=0)
                    if magnitude:
                        if sparse_template and any(c and i not in columns for i,c in enumerate(coefficients)):
                            continue
                        row = {columns[i]:v/magnitude for i,v in enumerate(coefficients) if v}
                        A.append(sparse(row))
                        rays.append((ray,magnitude,denom0))
            if sparse_template:
                print(f"transferred Gram constraints mask={mask} rays={len(rays)}",flush=True)
        if inst.is_stationary:
            E.append(csr_matrix(vir))
        rhs=np.zeros(len(E))
        rhs[rhs0]=1
        rhs[first_normalization:first_normalization+len(normalizations)]=1
        inequalities = vstack([box_matrix,*A],format="csr")
        inequality_count = inequalities.shape[0]
        mats=[vstack(E),inequalities,eye(n),-eye(n)]
        right=[rhs,np.zeros(inequality_count),np.ones(n),np.zeros(n)]
        cones=[clarabel.ZeroConeT(len(E)),clarabel.NonnegativeConeT(inequality_count+2*n)]
        blocks=[]
        kinds=[]
        # Each compact scalar block couples all linear edges to six squared
        # edges. Splitting that block before the squared terms disconnects
        # them from the constant and from the first group of linear moments.
        cap = 200 if backend == "dsdp" else 72 if ny <= 1100 else self.m+7 if reduced else 20
        def add_blocks(kind,source,block_cap=cap):
            for raw in source:
                for basis,norms,C in principal_blocks(*raw,block_cap):
                    pieces = [csr_matrix(C),csr_matrix((C.shape[0],n-ny-int(proposal_slack)))]
                    if proposal_slack and isinstance(kind,tuple):
                        diagonal = [i*(i+1)//2+i for i in range(len(basis))]
                        slack = csr_matrix(([-8.]*len(diagonal),(diagonal,[0]*len(diagonal))),shape=(C.shape[0],1))
                        pieces.append(slack)
                    elif proposal_slack:
                        pieces.append(csr_matrix((C.shape[0],1)))
                    mats.append(hstack(pieces))
                    right.append(np.zeros(C.shape[0]))
                    cones.append(clarabel.PSDTriangleConeT(len(basis)))
                    blocks.append((basis,norms))
                    kinds.append(kind)
        def projected_scalar_block(labels,indices,directions):
            norms = np.linalg.norm(directions,axis=1)
            basis = [[[code,int(v)] for code,v in zip(labels,row,strict=True) if v] for row in directions]
            constraints = []
            for i,v in enumerate(directions):
                for j,w in enumerate(directions[:i+1]):
                    coeffs = np.bincount(indices.ravel(),weights=np.outer(v,w).ravel(),minlength=ny)
                    constraints.append(-coeffs*((1 if i==j else np.sqrt(2))/(norms[i]*norms[j])))
            C = csr_matrix(np.stack(constraints))
            return hstack((C,csr_matrix((C.shape[0],n-ny)))),(basis,norms),clarabel.PSDTriangleConeT(len(norms))
        radial_labels = []
        if sparse_sextic and (geometric_splits or joint_radial) and backend=="clarabel" and not template:
            radial_labels = [moment_code(a) for a in mons]
            radial_indices = np.array([[basis_ids[a+b] for b in radial_labels] for a in radial_labels])
            for directions in getattr(self,"radial_gram_directions",()):
                matrix,block,cone = projected_scalar_block(radial_labels,radial_indices,directions)
                mats.append(matrix)
                right.append(np.zeros(matrix.shape[0]))
                blocks.append(block)
                kinds.append("scalar")
                cones.append(cone)
        if reduced and not sparse_template:
            codes = [moment_code(a) for a in mons]
            # Overlap the linear moments in each block of squared monomials.
            prefix = codes[:1+self.m]
            if joint_radial and not sparse_sextic:
                # Products of any two univariate linear/quadratic monomials
                # already have columns in the compact moment relaxation.
                add_blocks("scalar",self.localizer_block({0:1},basis_ids,ny,codes),len(codes))
            else:
                for start in range(1+self.m,len(codes),6):
                    slots = prefix+codes[start:start+6]
                    add_blocks("scalar",self.localizer_block({0:1},basis_ids,ny,slots))
            local_prefix = local_codes[:1+len(local_edges)]
            for start in range(len(local_prefix),len(local_codes),10):
                add_blocks("scalar",self.localizer_block({0:1},basis_ids,ny,local_prefix+local_codes[start:start+10]))
            if clique_codes:
                for start in range(11,len(clique_codes),10):
                    add_blocks("scalar",self.localizer_block({0:1},basis_ids,ny,clique_codes[:11]+clique_codes[start:start+10]))
            add_blocks("tensor",self.principal_kernel("tensor",radial_tensor,box,basis_ids,ny))
            add_blocks("harmonic4",self.principal_kernel("harmonic4",radial,box,basis_ids,ny))
            for kind,slots in (("center",list(range(self.n))),("tensor",list(range(self.m))),
                               ("harmonic4",harmonic_slots),*exterior_blocks):
                add_blocks(kind,self.principal_kernel(kind,slots,box,basis_ids,ny))
        elif not template:
            add_blocks("scalar",self.young_squares(basis_ids,mons,self.colored_classes(mask),ny,self.singleton_involution(mask)))
            for kind in ("center","tensor","harmonic4"):
                add_blocks(kind,self.harmonic_squares(mask,box,kind,basis_ids,ny,extended))
        def local_blocks(poly):
            if reduced:
                for o in orbits:
                    yield from self.localizer_block(poly,basis_ids,ny,[0,moment_code((o[0],))])
            else:
                yield from self.localizer_block(poly,basis_ids,ny)
        def add_rank_distance_cuts(cuts):
            for cut in cuts:
                vs,_,_ = cut
                edges = [census.edges(self.n).index(p) for p in combinations(vs,2)]
                widest = max(edges,key=lambda e:box[e][1]-box[e][0])
                poly = self.rank_distance_polynomial(box,cut)
                add_blocks(("rank_distance_local",cut),self.localizer_block(poly,basis_ids,ny,[0,moment_code((widest,))]))
                centered = self.centered_rank_polynomial(box,cut)
                add_blocks(("centered_rank_local",cut),self.localizer_block(centered,basis_ids,ny,[0]))
        if rank_distances:
            require(self.mixtures is None and not template,"rank distances need physical labeled edges")
            target = np.array([float(max(a,min(b,F(1)))) for a,b in box])
            energetic,_,_,_ = energy_rank_reference(self.n,box)
            initial = [*getattr(self,"rank_seeds",()),*([energetic] if energetic is not None else ()),
                       *propose_rank_distances(self.n,target,np.zeros(self.m),12)]
            add_rank_distance_cuts(dict.fromkeys(initial))
        if localize and not sparse_template:
            for kind,poly in mean_polys.items():
                codes = [0,moment_code((self.mean_cell[0][0],))]
                add_blocks(kind,self.localizer_block(poly,basis_ids,ny,codes))
            if virial_localizers:
                require(inst.is_stationary and self.mixtures is None,"stationary virial premise required")
                x = np.linspace(0,1,65)
                for focus in (False,True):
                    profile = []
                    for lo,hi in sorted(set(box)):
                        q = float(lo)+float(hi-lo)*x
                        r = np.sqrt(q)
                        u = np.exp(float(RHO)*(1-r))
                        weight = 1/(.15+np.abs(q-1)) if focus else None
                        _,b,a = np.polynomial.polynomial.polyfit(x,r*u*(u-1),2,w=weight)
                        profile.append(tuple(F(round(w*(1<<18)),1<<18) for w in (b,a)))
                    for sign in (-1,1):
                        slopes = tuple(tuple(str(sign*c) for c in pair) for pair in profile)
                        poly = self.virial_slack(box,slopes,sign)
                        add_blocks(("virial_local",(sign,slopes)),local_blocks(poly))
            for e,f in self.order:
                add_blocks(("order_local",(e,f)),local_blocks(self.ordered_difference(box,e,f)))
            for orbit in orbits:
                e = orbit[0]
                k = moment_code((e,))
                add_blocks(("edge_local",e),local_blocks({k:1,2*k:-1}))
            if self.mixtures is None:
                representatives = {vertices[0] for vertices in self.colored_classes(mask)}
            else:
                pairs = census.edges(self.n)
                representatives = {v for v in range(self.n)
                                   if all(len({v in pairs[e] for e in o})==1 for o in orbits)}
            for profile in self.energy_profiles(box):
                add_blocks(("energy_local",profile),local_blocks(self.energy_slack(box,profile,inst.U)))
                for v in sorted(representatives):
                    stronger = self.fragment_bounds is not None
                    label = "fragment_energy_local" if stronger else "star_energy_local"
                    poly = self.energy_slack(box,profile,inst.U,v,induced_floor=stronger)
                    add_blocks((label,(v,profile)),local_blocks(poly))
        if covariance:
            require(forces and self.mixtures is None and normalization is None,
                    "force covariance requires physical projected forces")
            for orbit in orbits:
                e = orbit[0]
                neighbors = [f for f in range(self.m) if (e,f) in force_products]
                segment,q,x = samples[e]
                r = np.sqrt(q)
                u = np.exp(float(RHO)*(1-r))
                h = u*(u-1)/r-np.polynomial.polynomial.polyval(x,list(map(float,force_fit[box[e]])))
                labels = [None,None,*neighbors]
                polynomials = [{},{0:1},*({0:-1,moment_code((f,)):2} for f in neighbors)]
                rows = []
                for i,f in enumerate(labels):
                    for j in range(i+1):
                        row = np.zeros(n)
                        if i==0:
                            row[segment] = h*h
                        elif j==0 and i==1:
                            row[segment] = h
                        elif j==0:
                            col = force_products[e,f]
                            row[col:col+2] = (max_residual,-max_residual)
                        else:
                            for col,c in vector(polynomial_product(polynomials[i],polynomials[j])).items():
                                row[col] = float(c)
                        rows.append(csr_matrix(-row*(1 if i==j else np.sqrt(2))))
                mats.append(vstack(rows))
                right.append(np.zeros(len(rows)))
                cones.append(clarabel.PSDTriangleConeT(len(labels)))
                blocks.append((labels,np.ones(len(labels))))
                kinds.append(("force_covariance",(e,neighbors)))
        if self.edge_objective is not None:
            require(self.n==5 and self.face_sign in (-1,1) and not inst.is_stationary and
                    self.mixtures is None,"weighted objective belongs to an oriented fragment")
            for orbit,segments in zip(orbits,sections,strict=True):
                require(all(self.edge_objective[e]==self.edge_objective[orbit[0]] for e in orbit),
                        "fragment objective does not preserve the marked edge")
                for segment in segments:
                    obj[segment] *= float(self.edge_objective[orbit[0]])
        mat=vstack(mats,format="csc")
        print(f"colored {mask} compact={reduced}: {ny} moments, {len(ranks)} rank rows, {mat.shape}, nnz={mat.nnz}",flush=True)
        settings=clarabel.DefaultSettings()
        settings.verbose=False
        settings.max_threads=1
        settings.time_limit=seconds
        if template and (not localize or sparse_template):
            from scipy.optimize import linprog, OptimizeWarning
            with catch_warnings():
                filterwarnings("ignore", message="Unrecognized options detected", category=OptimizeWarning)
                fitted = linprog(obj, A_ub=inequalities, b_ub=np.zeros(inequality_count), A_eq=vstack(E), b_eq=rhs,
                                 bounds=(0,1), method="highs" if sparse_template else "highs-ipm",
                                 options={"threads":1,"time_limit":seconds})
            if not fitted.success:
                return None
            z = np.r_[-fitted.eqlin.marginals,-fitted.ineqlin.marginals,np.zeros(2*n)]
            status,objective = fitted.message,fitted.fun
        elif backend == "dsdp":
            status, objective, z = dsdp_moments(mat, np.concatenate(right), obj,
                                                len(E), len(E)+inequality_count+2*n, blocks)
        else:
            if elastic:
                # Use a finite penalty on violations only when searching for
                # dual multipliers. Every recovered multiplier is subsequently
                # evaluated on the original physical constraints.
                shift = np.zeros(mat.shape[0])
                end = len(E)+inequality_count+2*n
                shift[len(E):end] = 1
                for labels,_ in blocks:
                    for j in range(len(labels)):
                        shift[end+(j+1)*(j+2)//2-1] = 1
                    end += len(labels)*(len(labels)+1)//2
                require(end==len(shift),"incorrect elastic Gram dimensions")
                augmented = hstack((mat,csr_matrix(-shift[:,None])),format="csc")
                last = csr_matrix(([-1.],([0],[n])),shape=(1,n+1))
                augmented = vstack((augmented,last),format="csc")
                result = clarabel.DefaultSolver(csc_matrix((n+1,n+1)),np.r_[obj,1024.],augmented,
                    np.r_[np.concatenate(right),0.],[*cones,clarabel.NonnegativeConeT(1)],settings).solve()
            else:
                result = clarabel.DefaultSolver(csc_matrix((n,n)),obj,mat,np.concatenate(right),cones,settings).solve()
            if rank_distances and not elastic and str(result.status) in ("Solved","AlmostSolved","MaxTime") and np.all(np.isfinite(result.x)):
                mean_x = np.array([result.x[basis_ids[moment_code((e,))]] for e in range(self.m)])
                var_x = np.array([result.x[basis_ids[2*moment_code((e,))]] for e in range(self.m)])-mean_x**2
                lows = np.array([float(a) for a,b in box])
                spans = np.array([float(b-a) for a,b in box])
                cuts = propose_rank_distances(self.n,lows+spans*mean_x,spans**2*np.maximum(var_x,0),12)
                extra = []
                for cut in propose_rank_distances(self.n,lows+spans*mean_x,np.zeros(self.m),24):
                    row = vector(self.centered_rank_polynomial(box,cut))
                    expectation = sum(float(c)*result.x[j] for j,c in row.items())
                    if expectation < -1.e-6 and cut not in cuts:
                        extra.append((-expectation/len(cut[0]),cut))
                cuts.extend(cut for _,cut in sorted(extra,reverse=True)[:12])
                if cuts:
                    lengths = [len(v) for v in (mats,right,cones,blocks,kinds)]
                    add_rank_distance_cuts(cuts)
                    augmented = vstack(mats,format="csc")
                    trial = clarabel.DefaultSolver(csc_matrix((n,n)),obj,augmented,np.concatenate(right),cones,settings).solve()
                    if (np.all(np.isfinite(trial.z)) and (str(trial.status) in ("PrimalInfeasible","AlmostPrimalInfeasible")
                            or np.isfinite(trial.obj_val_dual) and trial.obj_val_dual>result.obj_val_dual)):
                        mat,result = augmented,trial
                        print(f"accepted {len(cuts)} adaptive rank-distance cuts for {mask}",flush=True)
                    else:
                        for seq,length in zip((mats,right,cones,blocks,kinds),lengths,strict=True):
                            del seq[length:]
            if not elastic and spectral_bases and str(result.status) in ("Solved","AlmostSolved","MaxTime") and np.all(np.isfinite(result.x)):
                extra_mats,extra_blocks,extra_cones = [],[],[]
                for labels in spectral_bases:
                    indices = np.array([[basis_ids[a+b] for b in labels] for a in labels])
                    vals,vecs = np.linalg.eigh(np.asarray(result.x)[indices])
                    negative = np.flatnonzero(vals < -1.e-5)[:10]
                    if not len(negative):
                        continue
                    directions = np.rint(vecs[:,np.r_[negative,len(vals)-2,len(vals)-1]].T*4096).astype(int)
                    matrix,block,cone = projected_scalar_block(labels,indices,directions)
                    extra_mats.append(matrix)
                    extra_cones.append(cone)
                    extra_blocks.append(block)
                if extra_mats:
                    extended_mat = vstack((mat,*extra_mats),format="csc")
                    rhs2 = np.r_[np.concatenate(right),np.zeros(extended_mat.shape[0]-mat.shape[0])]
                    trial = clarabel.DefaultSolver(csc_matrix((n,n)),obj,extended_mat,rhs2,
                                                   [*cones,*extra_cones],settings).solve()
                    if np.all(np.isfinite(trial.z)):
                        result = trial
                        blocks.extend(extra_blocks)
                        kinds.extend(["scalar"]*len(extra_blocks))
            status,objective,z = result.status,result.obj_val_dual,result.z
            if elastic:
                z = z[:-1]
        split_hint = None
        if reduced and not template and backend=="clarabel" and np.all(np.isfinite(result.x)):
            if radial_labels and not elastic and str(status) in ("Solved","AlmostSolved","MaxTime","NumericalError"):
                # Principal blocks omit cross terms between different groups
                # of powers. On the next fit couple the observed negative
                # directions in the full radial Gram. Any integer combination
                # of these monomials is a valid scalar Gram basis on the new box.
                eigenvalues,vectors = np.linalg.eigh(np.asarray(result.x)[radial_indices])
                negative = np.flatnonzero(eigenvalues < -1.e-5)[:12]
                if len(negative):
                    positive = np.flatnonzero(eigenvalues>1.e-5)[-2:]
                    selected = np.r_[negative,positive]
                    directions = np.rint(4096*vectors[:,selected].T).astype(int)
                    prior_directions = getattr(self,"radial_gram_directions",())
                    self.radial_gram_directions = (*prior_directions[-1:],directions)
                    print(f"radial Gram {mask} minimum_eigenvalue={eigenvalues[0]:.5g} negative_directions={len(negative)}",flush=True)
            best = -1
            for orbit in orbits:
                e = orbit[0]
                if self.split_edges is not None and e not in self.split_edges:
                    continue
                code = moment_code((e,))
                mean = result.x[basis_ids[code]]
                var = result.x[basis_ids[2*code]]-mean**2
                a,b = support[e]
                value = max(0,var)*float(b-a)**2
                if a<b and value>best:
                    x = min(0.8,max(0.2,mean))
                    cut = branch._dyadic_between(a,b,a+(b-a)*F(round(1024*x),1024))
                    if cut is not None:
                        best,split_hint = value,[e,str(cut)]
            if forces or geometric_splits and not inst.is_stationary:
                best = 0.
                sensitivity = np.zeros(self.m)
                if geometric_splits:
                    codes = [moment_code((e,)) for e in range(self.m)]
                    means = np.array([result.x[basis_ids[k]] for k in codes])
                    widths = np.array([float(b-a) for a,b in box])
                    moments = np.array([[result.x[basis_ids[k+l]] for l in codes] for k in codes])
                    distance_covariance = (moments-np.outer(means,means))*np.outer(widths,widths)
                    ii,jj = np.triu_indices(self.n,1)
                    center = np.eye(self.n)-np.ones((self.n,self.n))/self.n
                    def gram(q):
                        distances = np.zeros((self.n,self.n))
                        distances[ii,jj] = distances[jj,ii] = q
                        return -center@distances@center/2
                    average = gram(np.array([float(a) for a,b in box])+widths*means)
                    _,vectors = np.linalg.eigh(average)
                    tail = vectors[:,-min(6,self.n-1):-3]
                    for orbit in orbits:
                        e = orbit[0]
                        if distance_covariance[e,e]>1.e-8:
                            slope = gram(distance_covariance[e]/distance_covariance[e,e])
                            sensitivity[e] = np.linalg.norm(slope@tail)
                for orbit,segments,(q,_) in zip(orbits,sections,radial_samples,strict=True):
                    if self.split_edges is not None and orbit[0] not in self.split_edges:
                        continue
                    segment, = segments
                    weights = np.maximum(0,result.x[segment])
                    if weights.sum()<=0:
                        continue
                    weights /= weights.sum()
                    r = np.sqrt(q)
                    u = np.exp(float(RHO)*(1-r))
                    features = np.stack((u*u-2*u,r*u*(u-1)),axis=1)
                    if geometric_splits:
                        features = np.column_stack((features,sensitivity[orbit[0]]*q))
                    mass = np.cumsum(weights)
                    sums = np.cumsum(weights[:,None]*features,axis=0)
                    for j in np.flatnonzero((mass>.04)&(mass<.96)):
                        m = mass[j]
                        delta = sums[j]/m-(sums[-1]-sums[j])/(1-m)
                        score = m*(1-m)*float(delta@delta)/len(orbit)**.5
                        if score<=best:
                            continue
                        target = (weights[:j+1]@q[:j+1]/m+weights[j+1:]@q[j+1:]/(1-m))/2
                        e = orbit[0]
                        a,b = support[e]
                        cut = branch._dyadic_between(a,b,F(float(target)))
                        if cut is not None:
                            best,split_hint = score,[e,str(cut)]
        print(f"colored {mask}: {status}, dual={objective}",flush=True)
        if backend=="clarabel" and not template and str(status)=="MaxTime":
            print(f"iterations={result.iterations} primal_residual={result.r_prim:.3g} dual_residual={result.r_dual:.3g}",flush=True)
        if not np.all(np.isfinite(z)):
            return None
        self.last_proposal_farkas = str(status) in ("PrimalInfeasible","AlmostPrimalInfeasible")
        self.last_proposal_above_cutoff = backend == "clarabel" and not template and objective > float(inst.U)
        if self.last_proposal_farkas:
            # Recover an ordinary energy bound by adding a multiple of the
            # infeasibility ray. The exact physical marginal still includes E.
            z = 128*np.asarray(z)
        elif objective is None or not np.isfinite(objective):
            return None
        scale=1<<46
        record=dict(mask=mask, scale=scale,box=[],rank=[],squares=[],marginals=[],
                    virial=round(z[len(E)-1]*scale) if inst.is_stationary else 0,degree=degree)
        if split_hint is not None:
            record["suggested_split"] = split_hint
        if bounds:
            record["local_axes"] = list(self.fixed)
        for orbit_index in range(len(orbits)):
            start=len(ranks)+1+orbit_index*(degree+1)
            record["marginals"].append([round(t*scale) for t in z[start:start+degree+1]])
        for (rows,cols,x,norm),v in zip(ranks,z):
            weight=round(v/norm*4096**4*scale)
            if weight:
                if cols is not None:
                    record["rank"].append([rows,cols,x,weight])
                else:
                    # Expanding the exterior product of four differences from
                    # the first clique vertex gives five signed anchor minors.
                    # Its squared norm uses ordinary mixed Gram minors at zero.
                    parts = [rows[:j]+rows[j+1:] for j in range(5)]
                    for j,r in enumerate(parts):
                        for k,c in enumerate(parts[:j+1]):
                            record["rank"].append([r,c,x,weight*(-1)**(j+k)*(1+(j!=k))])
        for (pos,neg),v in zip(boxes,z[len(E):]):
            weight=round(max(0,v)*scale)
            if weight:
                record["box"].append([pos,neg,weight])
        if kernels:
            record["spherical"] = [[t,vertices,w] for (t,vertices),v in zip(kernels,z[len(E)+len(boxes):])
                                   if (w:=round(max(0,v)*scale))]
        if projections:
            start = len(E)+len(boxes)+len(kernels)
            record["force_projections"] = [[*indices,w] for indices,v in zip(projections,z[start:])
                                           if (w:=round(max(0,v)*scale))]
            record["gamma_profile"] = [list(map(str,force_fit[q])) for q in sorted(set(box))]
            record["joint_force_errors"] = True
        if profile_rows:
            if profile_geometry:
                record["profile_geometry"] = profile_geometry
            start = len(E)+len(boxes)+len(kernels)+len(projections)+len(product_reps)
            record["profile_weights"] = [round(max(0,v)*scale) for v in z[start:start+profile_rows]]
        if budget_index is not None:
            record["budget_multiplier"] = round(max(0,z[len(E)+budget_index])*scale)
        if geometry_indices:
            weights = [round(max(0,z[len(E)+i])*scale/norm) for i,norm in geometry_indices]
            record["geometry_budget_multiplier"] = weights[0]
            if len(weights)>1:
                record["ancestor_multipliers"] = weights[1:]
        if energy_budget_indices:
            record["energy_budget_weights"] = [[j,kind,w] for j,kind,i,norm in energy_budget_indices
                                               if (w:=round(max(0,z[len(E)+i])*scale/norm))]
        if contacts:
            if stretch_counts:
                record["contact_mode"] = contact_mode
            start = len(E)+contact_start
            record["contact_counts"] = [[i,w] for i,v in enumerate(z[start:start+len(contacts)])
                                        if (w:=round(max(0,v)*scale))]
        if cover_indices:
            record["fragment_cover_version"] = 6 if use_cap else 2
            record["fragment_cover_weights"] = [[j,w] for j,i,norm in cover_indices
                                                if (w:=round(max(0,z[len(E)+i])*scale/norm))]
        if step_indices:
            record["fragment_step_weights"] = [[j,w] for j,i,norm in step_indices
                                               if (w:=round(max(0,z[len(E)+i])*scale/norm))]
        if histogram_indices:
            for size,index,k,shape,i,norm in histogram_indices:
                if w:=round(max(0,z[len(E)+i])*scale/norm):
                    field = "five_histograms" if size==5 else "six_histograms"
                    record.setdefault(field,[]).append([index,k,shape,w])
        if gradient_indices:
            record["fragment_gradient_weights"] = [[j,w] for j,i,norm in gradient_indices
                                                   if (w:=round(max(0,z[len(E)+i])*scale/norm))]
        if dilation_keys:
            start = len(E)+dilation_start
            record["dilations"] = [[t,i,w] for (t,i),v in zip(dilation_keys,z[start:])
                                   if (w:=round(max(0,v)*scale))]
        if signed_volume:
            record["signed_volume"] = round(max(0,z[len(E)+sign_index])*scale*4096**3/sign_norm)
            if signed_boxes:
                record["signed_volume_boxes"] = [[p,n,w] for (p,n,norm),v in
                    zip(signed_boxes,z[len(E)+sign_index+1:]) if (w:=round(max(0,v)*scale*4096**3/norm))]
        if height_rows:
            record["height_volumes"] = [[*pair,w] for pair,index,norm in height_rows
                if (w:=round(max(0,z[len(E)+index])*scale*4096**3/norm))]
        if normal_rows:
            record["normal_volumes"] = [[*params,w] for params,index,norm in normal_rows
                if (w:=round(max(0,z[len(E)+index])*scale*4096**3/float(norm)))]
        record["subsets"]=[round(max(0,v)*scale) for v in z[len(E)+ray_offset-len(subsets):len(E)+ray_offset]]
        for (ray,mag,den),v in zip(rays,z[len(E)+ray_offset:]):
            if v>0:
                gain = np.sqrt(v*float(F(den,mag)))*scale/template["scale"]
                factors = [[round(gain*x) for x in f] for f in ray["factors"]]
                record["squares"].append(dict(ray,factors=factors))
        idx=len(E)+inequality_count+2*n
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
            if isinstance(kind,tuple):
                name,data = kind
                if name=="force_covariance":
                    record.setdefault("force_covariance",[]).append([*data,factors])
                    continue
                block = dict(kind=name,basis=basis,factors=factors)
                if name in ("star_energy_local","fragment_energy_local"):
                    block["vertex"],block["profile"] = data
                elif name in ("star_tensor","fragment_tensor"):
                    block["vertex"],block["profile"],_ = data
                elif name=="virial_local":
                    block["sign"],block["profile"] = data
                elif name=="order_local":
                    block["pair"] = data
                elif name=="plane_tensor":
                    block["axis"] = data
                elif name in ("rank_distance_local","centered_rank_local"):
                    block["cut"] = data
                else:
                    block["edge" if name=="edge_local" else "profile"] = data
                record["squares"].append(block)
            else:
                record["squares"].append(dict(kind=kind,basis=basis,factors=factors))
        base.require(idx==len(z),"unread colored dual")
        return record

    def combined_energy_floor(self,inst,support,first,second,bands):
        """Mix two exact lower functions before minimizing over each physical edge."""
        require(inst.is_stationary and inst.n==self.n==N and self.mixtures is None and
                all("companion_radial_dual" not in dual for dual in (first,second)),
                "a radial combination needs two ordinary stationary octamer duals")
        left,right = {},{}
        a = self.colored_floor(inst,support,first,cell_costs=left,bands=bands)
        b = self.colored_floor(inst,support,second,cell_costs=right,bands=bands)
        corrections = [0]*7
        for orbit in self.edge_orbits():
            e = orbit[0]
            lo,hi,x = left[e]
            low,high,y = right[e]
            require((lo,hi)==(low,high),"combined marginal normalizations differ")
            n = max(len(x),len(y))
            require(n%len(x)==0 and n%len(y)==0,"incommensurate marginal subdivisions")
            # Each true edge is in one common subinterval. Its contribution
            # to either dual's slack is nonnegative on the certified domain.
            p = [max(0,(v*BUDGET_UNIT).__floor__()) for v in x]
            q = [max(0,(v*BUDGET_UNIT).__floor__()) for v in y]
            bins = range(n)
            if bands is not None:
                bins = sorted({j for l,h in bands[e] for j in range(
                    max(0,((l-lo)*n/(hi-lo)).__ceil__()-1),min(n-1,((h-lo)*n/(hi-lo)).__floor__())+1)})
                require(bins,"no interval in the common marginal domain")
            left_step,right_step = n//len(p),n//len(q)
            costs = [(p[j//left_step],q[j//right_step]) for j in bins]
            for k in range(1,8):
                corrections[k-1] += len(orbit)*min(k*u+(8-k)*v for u,v in costs)
        return max((k*a+(8-k)*b+F(corrections[k-1],BUDGET_UNIT))/8 for k in range(1,8))

    def colored_floor(self,inst,support,record,normalization=None,cap_premise=False,*,cell_costs=None,bands=None,
                      separable=None,residual_only=False):
        """Evaluate a dual on the uniform Aut(G) orbit of each physical configuration.

        The pairwise distances need not be invariant. Products are formed before
        averaging, and the bounds used to normalize each distance are invariant.
        Center and harmonic matrices are Grams before averaging: for harmonic
        degree l the entry is a positive multiple of |v|^l |w|^l P_l(cos theta)
        by the spherical harmonic addition formula in three dimensions.
        """
        mask=self.mask
        req=base.require
        if "companion_radial_dual" in record:
            req(normalization is None and not cap_premise and cell_costs is None and separable is None and not residual_only,
                "combined energy bound is only a terminal physical-cell proof")
            primary = {k:v for k,v in record.items() if k!="companion_radial_dual"}
            return self.combined_energy_floor(inst,support,primary,record["companion_radial_dual"],bands)
        req((inst.d,inst.n,inst.rho)==(3,self.n,RHO) and (inst.is_stationary or record["virial"]==0) and record["mask"]==mask,
            "different colored moment premises")
        physical = colored_support(support)
        box = colored_support(normalization) if normalization is not None else physical
        req(all(a<=l<=h<=b for (a,b),(l,h) in zip(box,physical,strict=True)), "moment support outside normalization")
        axes = record.get("local_axes",[])
        req(all(type(e) is int and e in self.fixed for e in axes), "invalid local moment coordinates")
        bounds = {e:((physical[e][0]-box[e][0])/(box[e][1]-box[e][0]),
                     (physical[e][1]-box[e][0])/(box[e][1]-box[e][0])) for e in axes}
        orbits=self.edge_orbits()
        req(all(len({(box[e],physical[e]) for e in orbit})==1 for orbit in orbits) and all(a<b for a,b in box),
            "colored normalization does not commute with the graph group")
        scale=record["scale"]
        degree=record["degree"]
        req(type(scale) is int and scale>0 and degree in (4,6),"invalid colored moment scale")
        ids,reps=self.moment_orbits(mask,degree)
        denom=scale**2*self.n**2*16*4096**4
        residual=[0]*len(reps)
        if "signed_volume" in record:
            w = record["signed_volume"]
            req(type(w) is int and w>=0,"invalid signed volume multiplier")
            for k,c in self.signed_volume_product(box).items():
                residual[ids[k]] -= w*c*(denom//(scale*4096**3))
        for p,n,w in record.get("signed_volume_boxes",[]):
            req(len(p)+len(n)<=degree-3 and all(type(e) is int and 0<=e<self.m for e in (*p,*n))
                and type(w) is int and w>=0,"invalid localized signed volume")
            poly = polynomial_product(self.signed_volume_product(box),moment_box_product(p,n))
            for k,c in poly.items():
                residual[ids[k]] -= w*c*(denom//(scale*4096**3))
        if "height_volumes" in record:
            products = self.height_volume_products(box)
            for i,j,w in record["height_volumes"]:
                req((i,j) in products and type(w) is int and w>=0,"unproved height sign")
                for k,c in products[i,j].items():
                    residual[ids[k]] -= w*c*(denom//(scale*4096**3))
        for anchor,guest,direction,focus,w in record.get("normal_volumes",[]):
            req(inst.is_stationary and type(w) is int and w>=0,"invalid normal force multiplier")
            for k,c in self.normal_volume_row(box,anchor,guest,direction,focus).items():
                residual[ids[k]] -= w*c*(denom//(scale*4096**3))
        def valid_edges(edges,maximum):
            req(len(edges)<=maximum and all(type(i) is int and 0<=i<self.m for i in edges),"invalid colored monomial")
        for pos,neg,weight in record["box"]:
            valid_edges([*pos,*neg],degree)
            req(type(weight) is int and weight>=0,"invalid colored box multiplier")
            for m,v in bounded_box_product(pos,neg,bounds).items():
                residual[ids[m]]-=v*weight*(denom//scale)
        for frequency,vertices,weight in record.get("spherical",[]):
            req(type(weight) is int and weight>=0,"invalid spherical multiplier")
            for m,v in self.spherical_row(box,frequency,vertices).items():
                residual[ids[m]]-=v*weight*(denom//scale)
        for frequency,weights,weight in record.get("radial_kernels",[]):
            req(type(weight) is int and weight>=0,"invalid weighted kernel multiplier")
            for m,v in self.weighted_kernel(box,frequency,weights).items():
                residual[ids[m]]-=v*weight*(denom//scale)
        projected = defaultdict(lambda:[F(0),F(0),F(0)])
        h_linear = Counter()
        h_square = Counter()
        cross_terms = Counter()
        req("force_covariance" not in record or (record.get("joint_force_errors") is True
            and "force_projections" in record),"unattached force covariance")
        if "force_projections" in record:
            req(inst.is_stationary and self.mixtures is None and normalization is None,
                "stationary force used with different premises")
            profile = dict(zip(sorted(set(box)),(tuple(map(F,v)) for v in record["gamma_profile"]),strict=True))
            req(all(len(v) in (3,4) for v in profile.values()),"invalid force profile degree")
            for i,k,sign,weight in record["force_projections"]:
                req(type(weight) is int and weight>=0,"invalid force projection multiplier")
                poly,channels = self.force_projection(box,profile,i,k,sign)
                for m,v in poly.items():
                    residual[ids[m]] += v*weight*(denom//scale)
                for edge,values in channels.items():
                    for j,v in enumerate(values):
                        projected[edge][j] += F(weight,scale)*v
            for edge,neighbors,factors in record.get("force_covariance",[]):
                req(type(edge) is int and 0<=edge<self.m and all(type(f) is int and 0<=f<self.m
                    and f!=edge for f in neighbors) and len(set(neighbors))==len(neighbors),
                    "invalid force covariance edges")
                for factor in factors:
                    req(len(factor)==2+len(neighbors) and all(type(v) is int for v in factor),
                        "invalid force covariance factor")
                    a,b,*cs = factor
                    # Subtract [a*h_e+b+sum c_f*(2*x_f-1)]^2. The mixed
                    # h_e terms combine with the exact projected force identities.
                    poly = {0:b-sum(cs),**{moment_code((f,)):2*c for f,c in zip(neighbors,cs) if c}}
                    for mon,v in polynomial_product(poly,poly).items():
                        residual[ids[mon]] -= v*(denom//scale**2)
                    h_square[edge] += F(a*a,scale**2)
                    h_linear[edge] -= F(2*a*b,scale**2)
                    for f,c in zip(neighbors,cs):
                        cross_terms[edge,f] -= F(2*a*c,scale**2)
            if record.get("joint_force_errors") is True:
                for e,error in enumerate(self.joint_force_errors(box,record["force_projections"],scale,cross_terms)):
                    projected[e][2] = error
        for rows,cols,x,weight in record["rank"]:
            req(all(len(a)==4 and tuple(sorted(set(a)))==tuple(a) and all(type(i) is int and 1<=i<self.n for i in a)
                    for a in (rows,cols)) and type(weight) is int,"invalid colored rank minor")
            valid_edges(x,degree-4)
            k=moment_code(x)
            for m,v in self.colored_minor(box,tuple(rows),tuple(cols)).items():
                residual[ids[m+k]]+=v*weight*(denom//(4096**4*scale))
        monomials={moment_code(a) for k in range(1+degree//2)
                   for a in combinations_with_replacement(range(self.m),k)}
        for block in record["squares"]:
            req(block["kind"]!="virial_local" or inst.is_stationary,"nonstationary virial localizer")
            ceiling = inst.U if (cap_premise or inst.n==N and inst.is_stationary) else None
            self.subtract_square(box,block,ids,degree,denom,scale,monomials,residual,ceiling)
        req(len(record["marginals"])==len(orbits) and type(record["virial"]) is int,"invalid colored marginals")
        lower=F(0)
        energy_weights=([sum(self.edge_objective[e] for e in orbit) for orbit in orbits]
                        if self.edge_objective is not None else list(map(len,orbits)))
        scaled_energy = defaultdict(Counter)
        if "dilations" in record:
            req(self.mixtures is None and normalization is None and separable is None,"invalid dilated subset domain")
            rows = self.dilation_rows()
            for t,i,w in record["dilations"]:
                t = F(t)
                req(t>0 and type(i) is int and 0<=i<len(rows) and type(w) is int and w>=0,"invalid scaled subset dual")
                counts,floor = rows[i]
                lower += F(w,scale)*floor
                for orbit,count in zip(orbits,counts,strict=True):
                    if count and w:
                        scaled_energy[orbit[0]][t] -= F(count*w,scale)
        contact_terms = defaultdict(Counter)
        histogram_terms = {}
        shapes = [(size,frontiers,entries) for size,frontiers,field in
                  ((5,self.five_frontiers,"five_histograms"),(6,self.six_frontiers,"six_histograms"))
                  for entries in record.get(field,())]
        for size,frontiers,(index,j,penalties,w) in shapes:
            req(self.mixtures is None and normalization is None and separable is None and type(w) is int and w>=0
                and size<self.n and type(index) is int and 0<=index<len(frontiers),"unattached proper-fragment energy histogram")
            rows = self.fragment_histogram_counts(size)
            req(type(j) is int and 0<=j<len(rows),"invalid induced histogram occurrence")
            cap,leaves,base_floor = frontiers[index]
            lower += F(w,scale)*fragment_histogram_floor(cap,leaves,penalties,max(LOWER[size],base_floor) if size==6 else None)
            for k,(orbit,count) in enumerate(zip(orbits,rows[j],strict=True)):
                if count:
                    energy_weights[k] -= F(w*count,scale)
                    costs = histogram_terms.setdefault(orbit[0],[0]*40)
                    for h,p in enumerate(penalties):
                        costs[h] += w*count*p
        if record.get("frontier_count_weights"):
            req(self.frontier_contacts and self.mixtures is None and normalization is None and separable is None
                and (inst.n==N and inst.is_stationary or inst.n<N and cap_premise),"unattached fragment contact frontier")
            rows = self.frontier_count_rows(inst,box)
            for index,weight in record["frontier_count_weights"]:
                req(type(index) is int and 0<=index<len(rows) and type(weight) is int and weight>=0,"invalid frontier count multiplier")
                counts,hits,cut,above,floor,loss = rows[index]
                w = F(weight,scale)
                lower += w*floor
                for j,(o,c,h) in enumerate(zip(orbits,counts,hits,strict=True)):
                    energy_weights[j] -= w*c
                    if h:
                        e = o[0]
                        near = (box[e][0],cut) if above else (cut,box[e][1])
                        contact_terms[e][near] += w*h*loss
        for vertices,intervals,weight in record.get("forbidden_five",[]):
            req(self.mixtures is None and normalization is None and separable is None and
                len(vertices)==5 and list(vertices)==sorted(set(vertices)) and
                all(type(i) is int and 0<=i<self.n for i in vertices) and type(weight) is int and weight>=0 and
                excluded_five_box(tuple(map(tuple,intervals))),"uncertified five-point distance obstruction")
            lower += F(weight,scale)
            for pair,(l,h) in zip(combinations(vertices,2),intervals,strict=True):
                e = census.edges(self.n).index(pair)
                rep = next(o[0] for o in orbits if e in o)
                contact_terms[rep][F(l,4096),F(h,4096)] += F(weight,scale)
        for pieces,intervals,weight in record.get("packed_five",[]):
            req(self.mixtures is None and normalization is None and separable is None and type(weight) is int
                and weight>=0 and len(intervals)==self.m and 1<len(pieces)<=comb(self.n,5),
                "invalid combined five-point obstructions")
            limits = tuple(map(tuple,intervals))
            req(all(len(x)==2 and all(type(t) is int for t in x) and 0<=x[0]<=x[1] for x in limits),
                "invalid combined distance intervals")
            union,patterns = 0,[]
            for vertices in pieces:
                req(len(vertices)==5 and list(vertices)==sorted(set(vertices))
                    and all(type(i) is int and 0<=i<self.n for i in vertices),"invalid five-point subset")
                bits = five_obstruction_edges(self.n,box,limits,vertices)
                req(bits is not None,"unverified combined five-point obstruction")
                patterns.append(bits)
                union |= bits
            lower += F(contact_hit_count(patterns)*weight,scale)
            for e,(l,h) in enumerate(limits):
                if union>>e&1:
                    rep = next(o[0] for o in orbits if e in o)
                    contact_terms[rep][F(l,4096),F(h,4096)] += F(weight,scale)
        for factor,index,weight in record.get("scaled_fragments",[]):
            req(self.mixtures is None and normalization is None and separable is None and type(weight) is int and weight>=0,
                "invalid scaled conditional fragment multiplier")
            factor = F(factor)
            good,rows = self.scaled_fragment_rows(inst,factor)
            req(type(index) is int and 0<=index<len(rows),"unknown scaled fragment")
            counts,floor,loss = rows[index]
            w = F(weight,scale)
            lower += w*floor
            for orbit,count in zip(orbits,counts,strict=True):
                if count and w:
                    e = orbit[0]
                    scaled_energy[e][factor] -= w*count
                    if loss:
                        contact_terms[e][good[mask>>e&1]] += w*count*loss
        if "contact_counts" in record:
            req(self.mixtures is None and normalization is None and separable is None,"invalid contact bound domain")
            mode = record.get("contact_mode","geometry")
            req(mode in ("geometry","stretch","both"),"unrecognized contact rows")
            rows = self.contact_rows(inst,box) if mode!="stretch" else ()
            if mode!="geometry":
                rows = (*rows,*self.stretch_rows(inst,box))
            for i,weight in record["contact_counts"]:
                req(type(i) is int and 0<=i<len(rows) and type(weight) is int and weight>=0,
                    "invalid contact count multiplier")
                near,counts,hits = rows[i]
                lower += F(hits*weight,scale)
                for orbit,count in zip(orbits,counts,strict=True):
                    if weight and count:
                        e = orbit[0]
                        contact_terms[e][near[mask>>e&1]] += F(weight*count,scale)
        if record.get("fragment_cover_weights"):
            req(self.maximum_covers and all(5<=s<self.n for s,c in self.maximum_covers)
                and self.mixtures is None and normalization is None and separable is None,
                "missing fragment maximum premises")
            version = record.get("fragment_cover_version",1)
            req(version in (1,2,3,4,5,6) and (version<3 or inst.n==N and inst.U<=UPPER and inst.is_stationary
                                           or version in (5,6) and inst.n<N and cap_premise),
                "unknown or inapplicable conditional fragment row version")
            rows = self.maximum_cover_rows(box,enhanced=version>=2,integral=version>=3,
                                           overlap="packing" if version==6 else version>=4,
                                           ceiling=inst.U if version in (5,6) else UPPER)
            for i,weight in record["fragment_cover_weights"]:
                req(type(i) is int and 0<=i<len(rows) and type(weight) is int and weight>=0,"invalid fragment maximum multiplier")
                counts,costs,cut,floor,drop = rows[i]
                w = F(weight,scale)
                lower += w*floor
                for j,(group,count,cost) in enumerate(zip(orbits,counts,costs,strict=True)):
                    energy_weights[j] -= w*count
                    if cost:
                        e = group[0]
                        contact_terms[e][box[e][0],cut] += w*cost*drop
        if record.get("fragment_step_weights"):
            req(self.maximum_covers and all(5<=s<self.n for s,c in self.maximum_covers)
                and self.mixtures is None and normalization is None and separable is None,
                "missing fragment profile intervals")
            step_rows = self.maximum_cover_rows(box,enhanced=True,steps=True)
            for i,weight in record["fragment_step_weights"]:
                req(type(i) is int and 0<=i<len(step_rows) and type(weight) is int and weight>=0,"invalid profile multiplier")
                counts,channels,floor = step_rows[i]
                w = F(weight,scale)
                lower += w*floor
                for j,(group,count) in enumerate(zip(orbits,counts,strict=True)):
                    energy_weights[j] -= w*count
                    e = group[0]
                    for costs,cut,drop in channels:
                        if costs[j]:
                            contact_terms[e][box[e][0],cut] += w*costs[j]*drop
        force_gains = Counter()
        transport = {}
        if record.get("force_transport"):
            req(inst.is_stationary and self.mixtures is None and normalization is None and separable is None,
                "projected force transport needs a stationary configuration")
            for witness,weight in record["force_transport"]:
                req(type(weight) is int and weight>=0,"invalid force transport multiplier")
                diagonal,linear,hinges,ramps = force_transport_terms(self.n,box,witness)
                for orbit in orbits:
                    data = transport.setdefault(orbit[0],[0,0,Counter(),Counter()])
                    for edge in orbit:
                        data[0] += weight*diagonal[edge]
                        data[1] += weight*linear[edge]
                        for k,c in hinges[edge].items():
                            data[2][k] += weight*c
                        for k,c in ramps[edge].items():
                            data[3][k] += weight*c
        if record.get("fragment_gradient_weights"):
            req(inst.is_stationary and inst.n==N and self.gradient_short_cut is not None and self.mixtures is None and
                normalization is None and separable is None,"invalid deletion gradient premises")
            rows = self.fragment_gradient_rows(inst,box)
            for i,weight in record["fragment_gradient_weights"]:
                req(type(i) is int and 0<=i<len(rows) and type(weight) is int and weight>=0,"invalid deletion force multiplier")
                counts,floor,coefficients = rows[i]
                w = F(weight,scale)
                lower += w*floor
                for j,(orbit,count,c) in enumerate(zip(orbits,counts,coefficients,strict=True)):
                    energy_weights[j] -= w*count
                    force_gains[orbit[0]] += w*c
        budget_weight = record.get("budget_multiplier",0)
        geometry_weight = record.get("geometry_budget_multiplier",0)
        req(type(geometry_weight) is int and geometry_weight>=0,"invalid geometric budget multiplier")
        radial_budgets = []
        if record.get("energy_budget_weights"):
            req(self.geometry_budget is not None and self.mixtures is None and self.edge_objective is None and
                normalization is None and separable is None,"energy minorant lacks its source")
            sources = (self.geometry_budget,*self.geometry_budget.get("ancestors",()))
            for index,spatial,w in record["energy_budget_weights"]:
                req(type(index) is int and 0<=index<len(sources) and (type(spatial) is bool or spatial in
                    ("center","radial","center_gram","radial_gram","separated","separated_radial"))
                    and type(w) is int and w>=0,
                    "invalid energy minorant multiplier")
                data = sources[index]
                req(data["energy_floor"]==inst.U-data["slack"],"energy minorant belongs to another sublevel")
                piecewise = type(spatial) is str and spatial.startswith("separated")
                intercept,table = self.separated_energy_budget(box,index,spatial) if piecewise else (data["energy_floor"],data["table"])
                lower += F(w,scale)*intercept
                for j,orbit in enumerate(orbits):
                    energy_weights[j] -= F(w*len(orbit),scale)
                radial_budgets.append((w,table))
                if spatial and not piecewise:
                    for mon,c in self.inherited_geometry(box,index).items():
                        residual[ids[mon]] += c*w*(denom//scale)
                    if type(spatial) is str:
                        req(data.get("scalar_tangents"),"unattached scalar tangent")
                        rule = spatial.removesuffix("_gram")
                        for mon,c in self.inherited_scalar_tangent(box,index,rule).items():
                            residual[ids[mon]] += c*w*(denom//scale)
                        if spatial.endswith("_gram"):
                            req(data.get("center_tangents"),"unattached centered Gram tangent")
                            for mon,c in self.inherited_center_tangent(box,index,rule).items():
                                residual[ids[mon]] += c*w*(denom//scale)
        req(type(budget_weight) is int and budget_weight>=0,"invalid inherited marginal multiplier")
        if budget_weight:
            req(self.prior_budget is not None and self.mixtures is None and normalization is None,
                "inherited marginal multiplier lacks its root premise")
            lower -= F(budget_weight,scale)*self.prior_budget[0]
            radial_budgets.append((budget_weight,self.prior_budget[1]))
        history = record.get("ancestor_multipliers",[])
        req(isinstance(history,list) and (not history or self.geometry_budget is not None and
            len(history)==len(self.geometry_budget.get("ancestors",()))) and
            all(type(w) is int and w>=0 for w in history),"invalid ancestor budget multipliers")
        for index,weight in enumerate((geometry_weight,*history)):
            if not weight:
                continue
            req(self.geometry_budget is not None and self.mixtures is None and normalization is None,
                "unattached geometric budget multiplier")
            data = self.geometry_budget if index==0 else self.geometry_budget["ancestors"][index-1]
            lower -= F(weight,scale)*data["slack"]
            for mon,c in self.inherited_geometry(box,index).items():
                residual[ids[mon]] += c*weight*(denom//scale)
            radial_budgets.append((weight,data["table"]))
        if "profile_weights" in record:
            req(self.fragment_profiles and self.mixtures is None and inst.n==N,"missing fragment profiles")
            for weight,(poly,energy) in zip(record["profile_weights"],self.induced_profiles(box,record.get("profile_geometry",False)),strict=True):
                req(type(weight) is int and weight>=0,"invalid fragment profile multiplier")
                for m,v in poly.items():
                    residual[ids[m]] += weight*v*(denom//scale)
                for j,orbit in enumerate(orbits):
                    energy_weights[j] -= F(weight,scale)*sum(energy.get(e,0) for e in orbit)
        if "subsets" in record:
            subs=self.colored_subsets()
            req(len(record["subsets"])==len(subs),"incomplete colored subset dual")
            for weight,(counts,floor) in zip(record["subsets"],subs):
                req(type(weight) is int and weight>=0,"invalid subset multiplier")
                lower+=F(weight,scale)*floor
                for j,count in enumerate(counts):
                    energy_weights[j]-=F(weight,scale)*count
        mixtures = self.mixtures or [[(False,len(o),*physical[o[0]])] for o in orbits]
        if residual_only:
            req(normalization is None and self.mixtures is None and separable is None,
                "residual rebalancing requires ordinary physical edge coordinates")
            for orbit,values in zip(orbits,record["marginals"],strict=True):
                code = moment_code((orbit[0],))
                for k,v in enumerate(values):
                    residual[ids[k*code]] += v*(denom//scale)
            return residual,ids,reps,denom//scale
        for orbit,values,energy_weight,mixture in zip(orbits,record["marginals"],energy_weights,mixtures,strict=True):
            req(len(values)==degree+1 and all(type(v) is int for v in values),"invalid colored scalar polynomial")
            e=orbit[0]
            for k,v in enumerate(values):
                residual[ids[k*moment_code((e,))]]+=v*(denom//scale)
            lo,hi = box[e]
            if separable is not None:
                req(not inst.is_stationary and not cap_premise and physical==box and self.mixtures is None
                    and not projected and not self.fragment_profiles,"invalid fragment profile premises")
                per_edge = tuple(F(v,scale*len(orbit)) for v in values)
                for edge in orbit:
                    separable[edge] = (lo,hi,1-F(energy_weight,len(orbit)),per_edge)
                continue
            for _,count,a,b in mixture:
                alpha, beta = (a-lo)/(hi-lo), (b-a)/(hi-lo)
                fraction = F(count,len(orbit))
                polynomial = [fraction*sum(F(values[j],scale)*comb(j,k)*alpha**(j-k)*beta**k
                                           for j in range(k,len(values))) for k in range(len(values))]
                cells = [] if cell_costs is not None or bands is not None or radial_budgets or e in contact_terms or e in histogram_terms or force_gains[e] or transport else None
                tau = count*F(record["virial"],scale)
                if transport:
                    tau -= F(transport[e][0],scale)
                if projected:
                    add_tau,gamma,error = (sum(projected[f][j] for f in orbit) for j in range(3))
                    h = sum(h_linear[f] for f in orbit)
                    square = sum(h_square[f] for f in orbit)
                    # A*g-B*|g-p| = min_s (A+s*B)*g-s*B*p for s in {-1,1}.
                    # The two smooth branches each have a certified interpolation error.
                    branch_floors,branch_cells = [],[]
                    for sign in (-1,1):
                        adjusted = list(polynomial)
                        for k,c in enumerate(profile[box[e]]):
                            adjusted[k] += (h+sign*error)*c
                        local = [] if cells is not None else None
                        branch_floors.append(marginal_floor(a,b,adjusted,energy_weight,tau+add_tau,
                                                            gamma=gamma+h+sign*error,cell_minima=local,
                                                            square=square,profile=profile[box[e]],scaled=scaled_energy[e].items()))
                        branch_cells.append(local)
                    minimum = min(branch_floors)
                    if cells is not None:
                        cells = list(map(min,zip(*branch_cells,strict=True)))
                else:
                    minimum = marginal_floor(a,b,polynomial,fraction*energy_weight,tau,cell_minima=cells,slices=record.get("radial_slices",1024),
                                             scaled=scaled_energy[e].items())
                for w,budget_table in radial_budgets:
                    width = (b-a)/len(cells)
                    prior = budget_table[e]
                    req(all(budget_table[f]==prior for f in orbit),"noninvariant inherited budget")
                    gain = F(len(orbit)*w,scale*BUDGET_UNIT)
                    cells = [v+gain*budget_minimum(prior,a+i*width,a+(i+1)*width) for i,v in enumerate(cells)]
                    minimum = min(cells)
                if force_gains[e]:
                    step = (b-a)/len(cells)
                    table = radial_force_costs(a,b)
                    gain = force_gains[e]/BUDGET_UNIT
                    cells = [v+gain*budget_minimum(table,a+i*step,a+(i+1)*step) for i,v in enumerate(cells)]
                    minimum = min(cells)
                if transport:
                    _,linear,hinges,ramps = transport[e]
                    step = (b-a)/len(cells)
                    gamma_ranges = transport_gamma_ranges(a,b,len(cells))
                    cells = [v-transport_cell_upper(a+i*step,a+(i+1)*step,g,linear,hinges,ramps)/scale
                             for i,(v,g) in enumerate(zip(cells,gamma_ranges,strict=True))]
                    minimum = min(cells)
                if e in contact_terms:
                    width = (b-a)/len(cells)
                    for (left,right),penalty in contact_terms[e].items():
                        for i in range(len(cells)):
                            if a+i*width<left or a+(i+1)*width>right:
                                cells[i] -= penalty
                    minimum = min(cells)
                if e in histogram_terms:
                    step = (b-a)/len(cells)
                    for j in range(len(cells)):
                        l,h = distance_bin_span(a+j*step,a+(j+1)*step)
                        cells[j] -= F(max(histogram_terms[e][l:h+1]),4096*scale)
                    minimum = min(cells)
                if bands is not None:
                    req(all(bands[f]==bands[e] for f in orbit) and self.mixtures is None and normalization is None,
                        "marginal domains must commute with the averaging group")
                    width = (b-a)/len(cells)
                    # At a shared grid endpoint either incident cell gives a valid lower bound.
                    active = {i for l,h in bands[e] for i in range(max(0,((l-a)/width).__ceil__()-1),
                                                                    min(len(cells)-1,((h-a)/width).__floor__())+1)}
                    req(active,"no marginal cells cover the edge domain")
                    minimum = min(cells[i] for i in active)
                lower += minimum
                if cell_costs is not None:
                    req(self.mixtures is None and normalization is None,"cell costs need unmixed edge supports")
                    # The orbit polynomial is evaluated on the uniform group orbit.
                    # Each physical edge supplies 1/|orbit| of this marginal slack.
                    costs = tuple((v-minimum)/len(orbit) for v in cells)
                    for edge in orbit:
                        cell_costs[edge] = (a,b,costs)
        return lower+F(residual[0]+sum(min(0,c) for c in residual[1:]),denom)


EDGE_COUNT = comb(N, 2)

@lru_cache(maxsize=1024)
def gamma_residual(lo, hi):
    """Enclose gamma(q) - slope*q on the whole edge interval."""
    endpoints = [POTENTIAL.gamma_interval(base.Interval.rational(q)).bounds()[0] for q in (lo, hi)]
    slope = F(round((endpoints[1] - endpoints[0])/(hi - lo) * 4096), 4096) if hi > lo else F(0)
    coeff = (-slope, 0, 0, 0, 1, 0)
    lower = -base.morse_lift_upper(POTENTIAL, lo, hi, tuple(-a for a in coeff))
    upper = base.morse_lift_upper(POTENTIAL, lo, hi, coeff)
    return slope, F((lower*2**30).__floor__(), 2**30), F((upper*2**30).__ceil__(), 2**30)

def with_force_residuals(model):
    """McCormick inequalities for (gamma_e - a_e*q_e)*q_f."""
    m = len(model.box)
    cols = model.variables
    w = base.sdp._lift_indices(m)
    rows = []
    for e, (lo, hi) in enumerate(model.box):
        a, low, high = gamma_residual(lo, hi)
        for f, (lq, uq) in enumerate(model.box):
            z = cols["tau"][e] if e == f else cols["force_product"][e*(m-1)+f-(f>e)]
            qef = cols["W"][w[min(e, f), max(e, f)]]
            for g, q, sign in ((low,lq,-1), (high,uq,-1), (low,uq,1), (high,lq,1)):
                # sign * (gamma_e - a*q_e - g) * (q_f - q) <= 0.
                terms = [(z,sign), (qef,-sign*a), (cols["gamma"][e],-sign*q),
                         (cols["s"][e],sign*a*q), (cols["s"][f],-sign*g)]
                rows.append(base.sdp._row(terms, -sign*g*q, "force_residual_product"))
    return replace(model, inequalities=(*model.inequalities, *rows))

@lru_cache(maxsize=4)
def area_cone(wcols, size=N):
    # Binet-Cauchy: these are Gram entries of (2 v_i x v_j) with
    # v_i = x_i - x_0. Products of two squared distances are W columns.
    pairs = census.edges(size)
    lookup = sdp._lift_indices(len(pairs))
    def gram(i,j):
        terms = defaultdict(int)
        for a,b,sign in ((0,i,1),(0,j,1),(i,j,-1)):
            if a!=b:
                terms[pairs.index(tuple(sorted((a,b))))] += sign
        return terms
    wedges = tuple(combinations(range(1,size),2))
    entries = []
    for (i,j),(k,l) in combinations_with_replacement(wedges,2):
        terms = defaultdict(int)
        for a,b,sign in ((k,l,1),(l,k,-1)):
            for e,c in gram(i,a).items():
                for f,d in gram(j,b).items():
                    terms[wcols[lookup[min(e,f),max(e,f)]]] += sign*c*d
        entries.append(base.ExactRow(terms,0,"area_gram"))
    return sdp.PSDConeSpec("compression",len(wedges),tuple(entries))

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


def star_signature(mask):
    degrees = [0]*N
    for e,(i,j) in enumerate(census.edges(N)):
        if mask >> e & 1:
            degrees[i] += 1
            degrees[j] += 1
    return mask.bit_count(), max(degrees)


def star_domain(inst, signature, short_cut):
    # Relabel a vertex attaining the maximum weak degree as zero, then average
    # over permutations fixing zero. Each edge orbit has known weak/strong mass.
    total, degree = signature
    mask = (1 << (N-1)) - 1
    graph = ColoredMoments(N,mask)
    raw = colored_support(symmetric_support(inst,1,short_cut))
    support = [None]*comb(N,2)
    mixtures = []
    for orbit in graph.edge_orbits():
        weak = degree if orbit[0] < N-1 else total-degree
        require(0<=weak<=len(orbit),"invalid star histogram")
        mixture = [(flag,count,*interval) for flag,count,interval in
                   ((False,len(orbit)-weak,raw[1]),(True,weak,raw[0])) if count]
        mixtures.append(mixture)
        interval = min(a for _,_,a,_ in mixture), max(b for _,_,_,b in mixture)
        for e in orbit:
            support[e] = interval
    graph.mixtures = mixtures
    return graph,tuple(support)


def star_sweep(inst, pending, short_cut, seconds, localize=False):
    by_signature = defaultdict(list)
    for mask in pending:
        by_signature[star_signature(mask)].append(mask)
    for signature, masks in sorted(by_signature.items()):
        if stopping():
            return
        k,d = signature
        tag = "star_moment_localized" if localize else "star_moment"
        path = CHECKPOINTS / f"{tag}_{k}_{d}.json.gz"
        graph,support = star_domain(inst,signature,short_cut)
        if path.exists():
            result = read_json(path)
        else:
            proof = graph.construct_colored_moment(inst,support,seconds=seconds,localize=localize)
            if proof is None:
                print(f"star {signature} no dual for {len(masks)} graphs",flush=True)
                continue
            lower = graph.colored_floor(inst,support,proof)
            result = {"signature":[k,d], "dual":proof, "lower":str(lower)}
            write_json(path,result)
        lower = F(result["lower"])
        print(f"star {signature} graphs={masks} exact_floor={base.round_down(lower)}",flush=True)
        if lower>inst.U:
            for mask in masks:
                publish_exclusion_json(mask,"star_moment",result)


def partition_signature(mask, vertices, physical):
    labels = (*vertices,*(v for v in range(N) if v not in vertices))
    pairs = census.edges(N)
    size = len(vertices)
    classes = [[],[],[]]
    for i,j in pairs:
        e = pairs.index(tuple(sorted((labels[i],labels[j]))))
        classes[(i>=size)+(j>=size)].append(e)
    signature = []
    for group in classes:
        types = []
        for flag in (0,1):
            selected = [physical[e] for e in group if (mask>>e&1)==flag]
            if selected:
                lo = (64*min(a for a,_ in selected)).__floor__()
                hi = (64*max(b for _,b in selected)).__ceil__()
                types.append((flag,len(selected),lo,hi))
        signature.append(tuple(types))
    return size,tuple(signature)


def partition_domain(signature):
    size,counts = signature
    pairs = census.edges(N)
    marker = sum(1<<e for e,(i,j) in enumerate(pairs) if j<size)
    graph = ColoredMoments(N,marker)
    mixtures = []
    support = [None]*len(pairs)
    for orbit in graph.edge_orbits():
        i,j = pairs[orbit[0]]
        mixture = [(bool(flag),m,F(l,64),F(h,64)) for flag,m,l,h in counts[(i>=size)+(j>=size)]]
        require(sum(row[1] for row in mixture)==len(orbit),"incorrect partition mass")
        mixtures.append(mixture)
        bounds = min(row[2] for row in mixture),max(row[3] for row in mixture)
        for e in orbit:
            support[e] = bounds
    graph.mixtures = mixtures
    return graph,tuple(support)


def partition_sweep(inst,pending,short_cut,seconds,budget,localize):
    cases = defaultdict(list)
    for mask in pending:
        raw = symmetric_support(inst,mask,short_cut)
        physical = cap_fragment_support(inst,mask,raw,short_cut)
        if physical is None:
            continue
        best = None
        for size in (2,3):
            for vertices in combinations(range(N),size):
                signature = partition_signature(mask,vertices,physical)
                cost = sum(min(group[0][1],group[1][1]) for group in signature[1] if len(group)==2)
                # Prefer a pure edge orbit and a narrow normalization when possible.
                width = sum(sum(v[1] for v in group)*(max(v[3] for v in group)-min(v[2] for v in group))
                            for group in signature[1])
                score = cost,width, size
                if best is None or score<best[0]:
                    best = score,signature,vertices
        cases[best[1]].append((mask,best[2]))
    for signature,group in sorted(cases.items(),key=lambda item:(-len(item[1]),item[0]))[:budget]:
        if stopping():
            return
        graph,box = partition_domain(signature)
        key = "_".join(str(i) for rows in signature[1] for row in rows for i in row)
        path = CHECKPOINTS / f"partition_{signature[0]}_{int(localize)}_{key}.json.gz"
        if path.exists():
            record = read_json(path)
        else:
            proof = graph.construct_colored_moment(inst,box,seconds=seconds,localize=localize)
            if proof is None:
                print(f"partition {group[0][0]} has no dual for {len(group)} graphs",flush=True)
                continue
            bound = graph.colored_floor(inst,box,proof)
            record = {"lower":str(bound),"dual":proof}
            write_json(path,record)
        floor = F(record["lower"])
        print(f"partition masks={[m for m,_ in group]} floor={base.round_down(floor)}",flush=True)
        if floor>inst.U:
            for mask,vertices in group:
                publish_exclusion_json(mask,"partition_moment",dict(record,mask=mask,vertices=vertices))


@lru_cache(maxsize=64)
def budget_lift_grid(lo,hi):
    cells = []
    for part in range(4):
        a,b = (lo+(hi-lo)*F(j,4) for j in (part,part+1))
        values,curves,error = base.morse_lift_grid(POTENTIAL,a,b)
        n = len(curves)
        for j,hessian in enumerate(curves):
            l,h = a+(b-a)*F(j,n),a+(b-a)*F(j+1,n)
            cells.append((l,h,values[j],values[j+1],hessian,error))
    return cells


def budget_lift_intercept(prior,box,cs):
    lo,hi,values = prior
    cells = budget_lift_grid(lo,hi)
    require(len(values)%len(cells)==0,"incompatible marginal grids")
    stride = len(values)//len(cells)
    results = []
    for j,(a,b,left,right,hessian,error) in enumerate(cells):
        if b<box[0] or box[1]<a:
            continue
        ends = [sum(c*v[c>0] for c,v in zip(cs,sample,strict=True)) for sample in (left,right)]
        second = sum(c*v[c<0] for c,v in zip(cs,hessian,strict=True))
        upper = max(ends)-error*min(0,second)
        results.append(F(min(values[stride*j:stride*(j+1)]),BUDGET_UNIT)-upper)
    require(results,"lifted marginal support is empty")
    return min(results)


def pooled_budget_row(model,budget,weights):
    terms = {}
    offset = F(0)
    seen = set()
    for e,raw in weights:
        require(type(e) is int and 0<=e<len(model.box) and e not in seen and len(raw)==6 and
                all(type(v) is int for v in raw),"invalid pooled marginal plane")
        seen.add(e)
        cs = tuple(F(v,1<<18) for v in raw)
        offset += budget_lift_intercept(budget[1][e],model.box[e],cs)
        terms.update(dict(zip(base.morse_lift_columns(model,e),cs,strict=True)))
    return base.ExactRow(terms,budget[0]-offset,"pooled_marginal_sublevel")


def propose_budget_row(model,primal,budget):
    import numpy as np
    from scipy.optimize import linprog,OptimizeWarning
    weights = []
    for e,prior in enumerate(budget[1]):
        lo,hi,values = prior
        cells = budget_lift_grid(lo,hi)
        stride = len(values)//len(cells)
        samples,costs = [],[]
        for j,(a,b,left,right,_,_) in enumerate(cells):
            if a<=model.box[e][1] and model.box[e][0]<=b:
                samples.append([float((l[0]+r[1])/2) for l,r in zip(left,right,strict=True)]+[1.])
                costs.append(min(values[stride*j:stride*(j+1)])/BUDGET_UNIT)
        point = [primal[i] for i in base.morse_lift_columns(model,e)]
        with catch_warnings():
            filterwarnings("ignore",message="Unrecognized options detected",category=OptimizeWarning)
            lp = linprog(-np.array([*point,1.]),A_ub=samples,b_ub=costs,bounds=[(-32,32)]*6+[(None,None)],
                         options={"threads":1})
        if lp.success and lp.fun<0:
            raw = [round(c*(1<<18)) for c in lp.x[:6]]
            cs = tuple(F(v,1<<18) for v in raw)
            offset = budget_lift_intercept(prior,model.box[e],cs)
            if float(offset)+sum(float(v)*x for v,x in zip(cs,point,strict=True))>0:
                weights.append([e,raw])
    return weights


def force_moment_model(inst, mask, box, short_cut, bounds, cuts,budget=None,orientation=None):
    order = sdp.order_chain(N, mask)
    box = budget_support(box,budget)
    if box is None:
        return None
    support = fragment_exclusion_support(inst, mask, box, order, rank=True, prior=LOWER,
                                         short_cut=short_cut, radon=True, fragment_bounds=bounds)
    face_rows = []
    if support is not None and cuts.get("faces") is True:
        support = trilateration_support(inst,mask,support,order,True,True,face_rows,
                                        orientation=orientation,budget=budget)
    if support is None:
        return None
    model = curved_exclusion_model(inst, mask, support, order, cuts["rank"], LOWER,
                                   integrated_pairs=True, fragment_bounds=bounds)
    model = with_force_residuals(model)
    model = base.with_morse_lift_rows(base.with_pair_moment_rows(model, cuts["pair"]), cuts["lift"])
    rows = tuple(force_square_row(model, *row) for row in cuts["squares"])
    if cuts.get("faces") is True:
        model = simplex_frame_cones(add_face_rows(model,face_rows))
        rows += (base.ExactRow(sdp.energy_objective(model),inst.U,"sublevel_energy"),)
    if cuts.get("budget_rows"):
        require(budget is not None,"missing root marginal premise")
        rows += tuple(pooled_budget_row(model,budget,weights) for weights in cuts["budget_rows"])
    return replace(model, inequalities=(*model.inequalities,*rows),
                   psd_cones=(*model.psd_cones,area_cone(model.variables["W"])))


def normal_face_support(inst, mask, box, bounds, short_cut):
    order = sdp.order_chain(inst.n, mask)
    box = fragment_exclusion_support(inst,mask,box,order,rank=True,prior=LOWER,
                                     short_cut=short_cut,radon=True,fragment_bounds=bounds)
    if box is not None:
        box = trilateration_support(inst,mask,box,order,True)
    return box


def force_box_sample(inst,mask,box,short_cut,seconds,bounds,budget,enhanced,rounds,orientation=None):
    cuts = {"rank":[], "pair":[], "lift":[], "squares":[]}
    if enhanced:
        cuts["faces"] = True
    best = None
    split = None
    for step in range(1+rounds):
        model = force_moment_model(inst,mask,box,short_cut,bounds,cuts,budget,orientation)
        if model is None:
            row = {"cuts":cuts, "dual":None, "lower":None}
        else:
            result = sdp.solve(model, seconds=seconds, ceiling=UPPER if step else None)
            row = None
            if result.certificate is not None:
                floor = None if result.certificate["farkas"] else base.round_down(result.lower)
                row = {"cuts":cuts, "dual":result.certificate, "lower": None if floor is None else str(floor)}
        if row is not None and (row["lower"] is None or F(row["lower"]) > UPPER):
            return row,None
        if result.primal is not None:
            split = branch.k_choose_split(model,result.primal) or split
        if row is not None and (best is None or F(row["lower"])>F(best["lower"])):
            best = row
        if step==rounds or result.primal is None:
            break
        pooled = propose_budget_row(model,result.primal,budget) if budget is not None else []
        cuts = {**cuts,"rank":list(sdp.spectral_cuts(model,result.primal,limit=3)),
                "pair":base.propose_pair_moment_rows(model,result.primal),
                "lift":base.propose_morse_lift_rows(model,result.primal),
                "squares":propose_force_squares(model,result.primal)}
        if pooled:
            cuts["budget_rows"] = [*cuts.get("budget_rows",[]),pooled]
    return best,split or loc._split(model.box)


def force_moment_root(inst,mask,short_cut,seconds,enhanced=False,inherit=False,rounds=1):
    bounds = table_bounds()
    metadata = {}
    budget = None
    if enhanced:
        bounds,refs = tree_fragment_bounds(mask)
        metadata["fragment_support"] = refs
    if inherit:
        source = best_moment_root(mask)
        if source is not None:
            budget = root_marginal_budget(inst,mask,short_cut,source,construction=True)
            metadata["root_budget"] = source
    best,split = force_box_sample(inst,mask,sdp.initial_box(inst,mask),short_cut,seconds,bounds,budget,enhanced,rounds)
    if best is not None:
        best.update(metadata)
    if split is None:
        publish_exclusion_json(mask,"force_moment",best)
        print(f"force moment mask={mask} excluded floor={best['lower']}",flush=True)
        return
    if best is not None:
        path = CHECKPOINTS/f"force_moment_{mask}.json.gz"
        if not path.exists() or F(best["lower"])>F(read_json(path)["lower"]):
            write_json(path,best)
    print(f"force moment mask={mask} open floor={best and best['lower']}", flush=True)


def force_tree_roots(box,face,sharp_heights=False):
    if face is None:
        return [(0,box,None)]
    require(isinstance(face,list) and len(face)==3 and face==sorted(set(face))
            and all(type(v) is int and 0<=v<N for v in face),"invalid orientation face")
    # Fix the sign of the last free height by a common reflection. Zero
    # heights allow either sign, including a degenerate anchor triangle.
    count = 1<<(N-len(face)-1)
    return [(count-1+i,box,(tuple(face),i,sharp_heights)) for i in range(count)]


def force_moment_tree(inst,mask,short_cut,args):
    prefix = "oriented_height" if args.face_orientations else "ordered"
    path = CHECKPOINTS/f"{prefix}_force_tree_{mask}.json.gz"
    if path.exists():
        tree = read_json(path)
        bounds = dict(table_bounds())
        for s,c,*v in tree["fragment_support"]:
            row = read_json(fragment_moment_path(ARCHIVES,s,c,*v))
            bounds[s,c] = max(bounds[s,c],F(row["lower"]))
    else:
        bounds,refs = tree_fragment_bounds(mask)
        tree = {"mask":mask,"fragment_support":refs,"nodes":{}}
        if args.face_orientations:
            pairs = census.edges(N)
            def score(face):
                def weak(i,j):
                    return (mask>>pairs.index(tuple(sorted((i,j)))))&1
                return (sum(weak(i,j) for i,j in combinations(face,2)),
                        -sum(all(not weak(i,v) for i in face) for v in range(N) if v not in face))
            tree["orientation_face"] = list(min(combinations(range(N),3),key=score))
            tree["sharp_heights"] = True
        if args.inherited_marginals and (source:=best_moment_root(mask)) is not None:
            tree["root_budget"] = source
    prior = root_marginal_budget(inst,mask,short_cut,tree["root_budget"],construction=True) if "root_budget" in tree else None
    pending = deque(force_tree_roots(sdp.initial_box(inst,mask),tree.get("orientation_face"),tree.get("sharp_heights") is True))
    added = 0
    deadline = monotonic()+args.graph_seconds
    while pending:
        i,box,orientation = pending.popleft()
        key = str(i)
        if key not in tree["nodes"]:
            if stopping() or added>=args.nodes or monotonic()>=deadline:
                print(f"ordered force {mask} records={len(tree['nodes'])} frontier remains",flush=True)
                return
            leaf,split = force_box_sample(inst,mask,box,short_cut,args.seconds_per_node,bounds,prior,True,args.rounds,orientation)
            tree["nodes"][key] = leaf if split is None else {"split":[split[0],str(split[1])]}
            write_json(path,tree)
            added += 1
            print(f"ordered force {mask} node={i} {'closed' if split is None else 'split'} "
                  f"floor={leaf and leaf['lower']}",flush=True)
        if "split" in tree["nodes"][key]:
            e,cut = tree["nodes"][key]["split"]
            left,right = loc._child_boxes(box,e,F(cut))
            pending.extend(((2*i+1,left,orientation),(2*i+2,right,orientation)))
    publish_exclusion_json(mask,"force_moment",tree)


def cap_fragment_support(inst, mask, box, short_cut, fixed=(),marked_face=None):
    restricted = base.exclusion_support(inst,mask,box,(),rank=True,
                                        prior=base.START_BOUNDS | LOWER,short_cut=short_cut,radon=True)
    if restricted is None:
        return None
    # Subsequent moments average over all graph relabelings. Intersect every
    # member's valid bound, since the incoming sublevel is invariant.
    new = list(restricted)
    graph = ColoredMoments(inst.n,mask,fixed=fixed)
    graph.marked_face = marked_face
    for orbit in graph.edge_orbits():
        bounds = max(restricted[e][0] for e in orbit), min(restricted[e][1] for e in orbit)
        if bounds[0] > bounds[1]:
            return None
        for e in orbit:
            new[e] = bounds
    return tuple(new)


def cap_fragment_root_box(inst,mask,raw,short_cut,bounds):
    if bounds is not None:
        raw = fragment_exclusion_support(inst,mask,raw,(),rank=True,prior=base.START_BOUNDS|LOWER,
                                         short_cut=short_cut,radon=True,fragment_bounds=bounds)
        if raw is None:
            return None
    return cap_fragment_support(inst,mask,raw,short_cut)


def cap_fragment_geometry(inst, mask, box,bounds=None):
    model = sdp.make_model(inst, mask, box, is_stationary=False, symmetry=False, order=())
    model = base.with_integrated_pair_rows(base.with_subcluster_rows(model, base.START_BOUNDS | LOWER))
    cutoff = base.ExactRow(sdp.energy_objective(model),inst.U,"sublevel_energy")
    extra = () if bounds is None else tuple(induced_energy_rows(model,bounds))
    return replace(model, inequalities=(*model.inequalities,cutoff,*extra),
                   psd_cones=(*model.psd_cones,area_cone(model.variables["W"],inst.n)))


def cap_edge_bound(box, orbit, sign, bound):
    if bound is None:
        return None
    bound = F((bound*4096).__floor__(),4096)
    new = list(box)
    for e in orbit:
        lo,hi = box[e]
        new[e] = (max(lo,bound),hi) if sign==1 else (lo,min(hi,-bound))
        if new[e][0]>new[e][1]:
            return None
    return tuple(new)


def capped_moment(inst,mask,short_cut,seconds,backend,localize=False,*,compact=False,mixed_minors=False,
                  spectral=False,coordinate_seconds=None,induced_fragments=False,nested=False,extended=False,sparse_sextic=False):
    graph = ColoredMoments(inst.n,mask)
    outer = symmetric_support(inst,mask,short_cut)
    refs = {}
    if induced_fragments and inst.n>min(SIZES):
        graph.fragment_bounds,sources = tree_fragment_bounds(mask,inst.n)
        refs["fragment_support"] = sources
    box = cap_fragment_root_box(inst,mask,outer,short_cut,graph.fragment_bounds)
    proofs = []
    if box is not None:
        model = cap_fragment_geometry(inst,mask,box,graph.fragment_bounds)
        for orbit in graph.edge_orbits():
            for sign in (-1,1):
                result = sdp.solve(model, objective={model.variables["s"][orbit[0]]:sign},
                                   seconds=seconds if coordinate_seconds is None else coordinate_seconds)
                if result.certificate is None:
                    continue
                bound = None if result.certificate["farkas"] else result.lower
                narrowed = cap_edge_bound(box,orbit,sign,bound)
                if narrowed != box:
                    proofs.append([orbit[0],sign,result.certificate])
                    box = narrowed
                if box is None:
                    break
            if box is None:
                break
    print(f"capped {inst.n} mask={mask} ceiling={inst.U} coordinate_duals={len(proofs)}",flush=True)
    if nested and box is not None:
        require(graph.fragment_bounds is not None and inst.n>5 and localize,"nested fragment root needs lower-size bounds and a cap")
        refs["nested_maxima"] = selected_maximum_covers(mask,inst.n)
        refs["root_fragment_budget"] = read_json(CHECKPOINTS/f"moment_{inst.n}_{mask}.json.gz")
        refs["nested_root"] = True
        box = nested_fragment_root_domain(graph,inst,short_cut,box,refs,ARCHIVES)
    dual = None
    floor = inst.U
    if box is not None:
        dual = graph.construct_colored_moment(inst,box,seconds=seconds,backend=backend,localize=localize,
                                             compact=compact,mixed_minors=mixed_minors,spectral=spectral,extended=extended,
                                             sparse_sextic=sparse_sextic,rank_distances=nested,clique_minors=nested,joint_radial=nested)
        if dual is None:
            return
        floor = min(inst.U, graph.colored_floor(inst,box,dual,cap_premise=True))
        if nested and floor<inst.U:
            simple = radial_budget_certificate(graph)
            guaranteed = min(inst.U,graph.colored_floor(inst,box,simple,cap_premise=True))
            if guaranteed>floor:
                dual,floor = simple,guaranteed
    path = CHECKPOINTS / f"moment_{inst.n}_{mask}_capped_{inst.U.numerator}_{inst.U.denominator}.json.gz"
    if nested:
        path = path.with_name(path.name.replace("_capped_",f"_nested_root{6 if extended or sparse_sextic else 4}_"))
    if not path.exists() or F(read_json(path)["lower"])<floor:
        write_json(path, {"size":inst.n,"mask":mask,"lower":str(floor),"cap":str(inst.U),
                          "coordinates":proofs,"dual":dual,**refs})
    print(f"capped {inst.n} mask={mask} exact_floor={base.round_down(floor)}",flush=True)


def cover_support(inst,mask,box,short_cut,fixed=()):
    box = cap_fragment_support(inst,mask,box,short_cut,fixed)
    if box is None:
        return None
    box = trilateration_support(inst,mask,box,())
    if box is None:
        return None
    # Re-apply the contractions across the graph orbits after trilateration.
    return cap_fragment_support(inst,mask,box,short_cut,fixed)


def fragment_cover_box(inst,mask,support,short_cut,edge,orbit,a,b,maximum):
    if maximum:
        require(all(support[f]==support[edge] for f in orbit),"fragment maximum lacks an invariant interval")
        box = [(lo,min(hi,b)) if j in orbit else (lo,hi) for j,(lo,hi) in enumerate(support)]
    else:
        box = list(support)
    box[edge] = a,b
    return cover_support(inst,mask,tuple(box),short_cut,(edge,))


def attach_fragment_root_budget(graph,inst,short_cut,source):
    require(set(source)=={"size","mask","dual","lower"} and source["size"]==inst.n and source["mask"]==graph.mask
            and inst.n<N and not inst.is_stationary,"maximum cover needs an unconditional fragment dual")
    generic = ColoredMoments(inst.n,graph.mask)
    geometry = {}
    graph.prior_budget = conditional_moment_budget(generic,inst,symmetric_support(inst,graph.mask,short_cut),source,None,geometry)
    graph.geometry_budget = geometry


def scalar_tangent_factors(graph,proof,geometry):
    actions = graph.group()
    if proof["degree"]==4 and len(actions)<=128:
        labels = quadratic_labels(graph.m)
        omitted = []
        for block in proof["squares"]:
            if block["kind"]!="scalar":
                continue
            basis = block["basis"]
            nonlinear = [any(len(labels[k])>1 for k,w in b) for b in basis]
            for f in block["factors"]:
                if any(w and omit for w,omit in zip(f,nonlinear,strict=True)):
                    coeff = Counter()
                    for w,b in zip(f,basis,strict=True):
                        if w:
                            for k,c in b:
                                coeff[labels[k]] += w*c
                    omitted.append(tuple((m,c) for m,c in coeff.items() if c))
        # Basic retained geometry omits exactly these nonlinear scalar factors.
        # For each relabeling their squares bound the affine tangents in the
        # vector of degree-two monomials; no retained square is counted twice.
        if omitted:
            geometry["scalar_tangents"] = actions,tuple(omitted),proof["scale"]
        centered = []
        for block in proof["squares"]:
            if block["kind"]!="center":
                continue
            basis = block["basis"]
            varying = [any(k>=0 for (i,k),c in b) for b in basis]
            for f in block["factors"]:
                if not any(w and v for w,v in zip(f,varying,strict=True)):
                    continue
                rows = [Counter() for _ in range(graph.n)]
                sums = Counter()
                for w,b in zip(f,basis,strict=True):
                    if w:
                        for (i,k),c in b:
                            rows[i][k] += w*c
                            sums[k] += w*c
                q = tuple(tuple((k,graph.n*r[k]-c) for k,c in sums.items() if graph.n*r[k]!=c) for r in rows)
                centered.append((sum(c*c for r in q for k,c in r),q))
        if centered:
            geometry["center_tangents"] = actions,tuple(q for _,q in sorted(centered,reverse=True)[:24]),proof["scale"]


def tangent_pivot(data,box,rule):
    require(rule in ("center","radial"),"invalid energy tangent anchor")
    result = []
    for (a,b),(lo,hi),table in zip(data["box"],box,data["table"],strict=True):
        center = (lo+hi)/2
        if rule=="radial":
            first,last = budget_indices(table,lo,hi)
            j = min(range(first,last+1),key=lambda k:(table[2][k],abs(2*k+1-len(table[2]))))
            center = max(lo,min(hi,a+(b-a)*F(2*j+1,2*len(table[2]))))
        result.append(round(256*(center-a)/(b-a)))
    return result


def nested_fragment_root_domain(graph,inst,short_cut,box,row,directory):
    graph.maximum_covers = maximum_cover_data(directory,row["nested_maxima"])
    require(graph.maximum_covers and graph.fragment_bounds is not None,"missing nested root fragment bounds")
    attach_fragment_root_budget(graph,inst,short_cut,row["root_fragment_budget"])
    box = contract_geometric_budgets(box,graph.geometry_budget,graph.order)
    if box is not None:
        box = maximum_fragment_support(inst,graph.mask,box,graph.maximum_covers,graph.fragment_bounds)
    if box is not None:
        box = local_fragment_support(graph,inst,box,short_cut,{},graph.maximum_covers)
    return box


def proper_face_cases(n,mask,face,fixed=()):
    pairs = census.edges(n)
    guests = tuple(v for v in range(n) if v not in face)
    triangle = {pairs.index(p) for p in combinations(face,2)}
    actions = []
    for p in ColoredMoments(n,mask,fixed=fixed).group():
        if {p[e] for e in triangle}==triangle:
            images = [next(w for w in pairs[p[pairs.index(tuple(sorted((face[0],v))))]] if w not in face) for v in guests]
            actions.append(tuple(guests.index(w) for w in images))
    top = (1<<len(guests))-1
    cases = set()
    for pattern in range(1<<(len(guests)-1)):
        images = [sum(((pattern>>i)&1)<<j for i,j in enumerate(p)) for p in actions]
        cases.add(min(min(v,top^v) for v in images))
    return guests,sorted(cases)


def proper_minimizer_cases(inst,mask,short_cut,root):
    # Fix translation. The diameter bound makes the closed graph domain
    # compact. A minimum is stationary in its interior; otherwise a pair
    # lies on a distance bound or at one of the two Morse color thresholds.
    # Only the interior case invokes the isolated fragment force equations.
    raw = symmetric_support(inst,mask,short_cut)
    roots = [q.square().bounds() for q in morse_color_roots(inst.tau)]
    cases = [(root,(),True)]
    for orbit in ColoredMoments(inst.n,mask).edge_orbits():
        e = orbit[0]
        a,b = raw[e]
        ranges = []
        for l,h in sorted(((a,a),(b,b),*roots)):
            if h<a or b<l:
                continue
            lo,hi = max(root[e][0],l-F(1,4096)),min(root[e][1],h+F(1,4096))
            if lo<=hi:
                if ranges and lo<=ranges[-1][1]:
                    ranges[-1] = ranges[-1][0],max(hi,ranges[-1][1])
                else:
                    ranges.append((lo,hi))
        for l,h in ranges:
            cell = list(root)
            cell[e] = l,h
            cases.append((tuple(cell),(e,),False))
    return cases


def proper_energy_cases(n,mask,seeds,face,key):
    size,code = key
    pairs = census.edges(n)
    occurrences = [edges for s,c,edges in induced(n,mask,(size,)) if c==code]
    require(occurrences,"energy partition lacks its induced fragment")
    triangle = max(combinations(range(n),3),key=lambda f:sum(all(pairs.index(p) in edges for p in combinations(f,2))
                                                             for edges in occurrences))
    selected = tuple(e for e in sorted(occurrences) if all(pairs.index(p) in e for p in combinations(triangle,2)))[:4]
    require(selected,"no common triangle in the energy partition")
    cases = []
    for cell,fixed,order,prior,spatial,sign,critical in seeds:
        graph = ColoredMoments(n,mask,fixed=fixed)
        if face is not None:
            guests = tuple(v for v in range(n) if v not in face)
            graph.marked_face = (face,tuple(v for k,v in enumerate(guests) if not sign>>k&1),
                                 tuple(v for k,v in enumerate(guests) if sign>>k&1))
        actions = graph.group()
        require(all(all(cell[e]==cell[p[e]] for e in range(graph.m)) and
                    {(p[e],p[f]) for e,f in order}==set(order) for p in actions),
                "fragment energy partition requires an invariant seed")
        images = {p:tuple(tuple(sorted(p[e] for e in edges)) for edges in selected) for p in actions}
        for bits in range(1<<len(selected)):
            high = frozenset(edges for j,edges in enumerate(selected) if bits>>j&1)
            low = frozenset(selected)-high
            def image_sets(p):
                return (frozenset(im for im,src in zip(images[p],selected) if src in high),
                        frozenset(im for im,src in zip(images[p],selected) if src in low))
            if any(set(images[p])==set(selected) and tuple(sorted(image_sets(p)[0]))<tuple(sorted(high))
                   for p in actions):
                continue
            axes,stabilizer = list(fixed),list(actions)
            while True:
                bad = [p for p in stabilizer if image_sets(p)!=(high,low)]
                if not bad:
                    break
                e = max(range(len(pairs)),key=lambda j:(sum(p[j]!=j for p in bad),-sum(p[j]!=j for p in stabilizer)))
                axes.append(e)
                stabilizer = [p for p in stabilizer if p[e]==e]
            cases.append((cell,tuple(axes),order,prior,spatial,sign,critical,(tuple(sorted(high)),tuple(sorted(low)))))
    return cases


def proper_energy_support(graph,inst,box,short_cut,key,cap,assignment,sources,*,ordered=False):
    high,low = assignment
    graph.partition_fragments = tuple(sorted((*high,*low)))
    size,code = key
    require(any(c>=cap for c,_,_ in sources[key]),"low-energy branch lacks a covering fragment")
    rows = []
    for edges in high:
        graph.local_fragment_floors[edges] = max(cap,graph.local_fragment_floors.get(edges,cap))
    out = list(box)
    for edges in low:
        # The complementary case includes equality. Every configuration
        # strictly below this threshold has a representative in the low cover.
        rows.append(({e:-1 for e in edges},-cap,"fragment_energy_case"))
        bits = sum(((graph.mask>>e)&1)<<j for j,e in enumerate(edges))
        permutation = canonical_edge_map(size,bits,code)
        mapping = dict(zip(edges,permutation,strict=True))
        comparisons = tuple((mapping[e],mapping[f]) for e,f in graph.order if e in mapping and f in mapping) if ordered else ()
        canonical = [None]*len(edges)
        for e,j in zip(edges,permutation,strict=True):
            canonical[j] = out[e]
        domain = tuple(canonical)
        for ceiling,leaves,_ in sources[key]:
            if cap<=ceiling:
                domain = fragment_frontier_hull(domain,ColoredMoments(size,code).group(),leaves,cap,comparisons)
                if domain is None:
                    return None
        for e,j in zip(edges,permutation,strict=True):
            out[e] = domain[j]
    graph.marked_rows = (*graph.marked_rows,*rows)
    out = fragment_exclusion_support(inst,graph.mask,tuple(out),graph.order,rank=True,prior=LOWER if inst.n==N else base.START_BOUNDS|LOWER,
                                     short_cut=short_cut,radon=True,fragment_bounds=graph.fragment_bounds,
                                     occurrences=graph.local_fragment_floors)
    return None if out is None else cap_fragment_support(inst,graph.mask,out,short_cut,graph.fixed,graph.marked_face)


def proper_tree_walk(inst,mask,short_cut,root,bounds,record,directory,*,journal=None,seconds=30,limit=0,wall=0,
                     rank_envelope=False,rank_only=False,weighted_rank=False,transport_forces=False,scaled_fragments=False,
                     cost_cover=None,sparse_sextic=False):
    """Split a capped proper fragment while preserving bounds from its smaller induced fragments."""
    require(5<=inst.n<N and not inst.is_stationary and (bounds is not None or inst.n==5),"invalid proper fragment tree")
    require(cost_cover is None or not record.get("minimizer_boundaries"),
            "a minimum-only partition cannot cover a physical embedded fragment")
    target = F(record.get("target_floor",inst.U))
    require(target<=inst.U,"proper lower target exceeds its sublevel premise")
    generic = ColoredMoments(inst.n,mask)
    attach_fragment_root_budget(generic,inst,short_cut,record["root_fragment_budget"])
    refs = record["nested_maxima"]
    covers = maximum_cover_data(directory,refs)
    costs = fragment_bin_sources(directory,refs,inst,short_cut)
    proper_sources = proper_frontier_data(directory,record.get("proper_fragment_trees",()))
    contact_frontiers = fragment_frontier_counts(proper_sources)
    if proper_sources:
        bounds = dict(bounds)
        for key,frontiers in proper_sources.items():
            if bounds[key] is not None:
                bounds[key] = max(bounds[key],*(v[2] for v in frontiers))
    nodes = record["proper_tree"]
    face = None
    marked = {}
    if "proper_face" in record:
        face = tuple(record["proper_face"])
        require(len(face_guests(mask,face,inst.n))>=2,"proper orientation needs two common guests")
        for item in record["marked_fragments"]:
            label = item["weak"],item["sign"],item["mode"]
            require(label not in marked,"duplicate signed fragment premise")
            marked[label] = F(item["lower"]) if journal is not None else marked_fragment_floor(inst,short_cut,item)
    domains = proper_minimizer_cases(inst,mask,short_cut,root) if record.get("minimizer_boundaries") is True else [(root,(),False)]
    seeds = [(cell,fixed,critical,(),generic.prior_budget,generic.geometry_budget) for cell,fixed,critical in domains]
    if "initial_cover" in record:
        require(inst.n==5 and face is None and not record.get("minimizer_boundaries") and bounds is None,
                "invalid five-point diameter cover")
        cover = record["initial_cover"]
        axis = cover["edge"]
        orbit = next(o for o in generic.edge_orbits() if o[0]==axis)
        cuts = tuple(map(F,cover["cuts"]))
        require(cover["maximum"] is True and cover["root_normalization"] is False and
                (cuts[0],cuts[-1])==root[axis] and len(cuts)==len(cover["leaves"])+1 and
                all(a<b for a,b in zip(cuts,cuts[1:])),"incomplete five-point diameter partition")
        seeds = []
        source_graph = ColoredMoments(inst.n,mask,fixed=(axis,))
        order = tuple((axis,f) for f in orbit if f!=axis)
        source_graph.order = order
        for a,b,leaf in zip(cuts[:-1],cuts[1:],cover["leaves"],strict=True):
            sub = fragment_cover_box(inst,mask,root,short_cut,axis,orbit,a,b,True)
            if sub is None:
                require(leaf=={"dual":None,"floor":None},"unexpected proof on empty diameter bin")
                continue
            floor = source_graph.colored_floor(inst,sub,leaf["dual"],cap_premise=True)
            require(str(floor)==leaf["floor"],"five-point diameter premise differs")
            if floor<inst.U:
                spatial = {}
                prior = conditional_moment_budget(source_graph,inst,sub,{"lower":str(floor),"dual":leaf["dual"]},
                                                  None,spatial,cap_premise=True)
                spatial["ancestors"] = geometric_ancestors(generic.geometry_budget)
                seeds.append((sub,(axis,),False,order,prior,spatial))
    cases = []
    for cell,fixed,critical,order,prior,spatial in seeds:
        patterns = [None]
        if face is not None:
            guests,patterns = proper_face_cases(inst.n,mask,face,fixed)
        for sign in patterns:
            axes,comparisons = tuple(fixed),tuple(order)
            steps = record.get("ordered_steps",0)
            require(type(steps) is int and 0<=steps<=3,"invalid proper fragment orbit order")
            hint = record["root_fragment_budget"]["dual"].get("suggested_split",[-1])[0]
            for _ in range(steps):
                ordered = ColoredMoments(inst.n,mask,fixed=axes)
                if face is not None:
                    ordered.marked_face = (face,tuple(v for k,v in enumerate(guests) if not sign>>k&1),
                                           tuple(v for k,v in enumerate(guests) if sign>>k&1))
                actions = ordered.group()
                require(all(all(cell[e]==cell[p[e]] for e in range(ordered.m)) and
                            {(p[e],p[f]) for e,f in comparisons}==set(comparisons) for p in actions),
                        "proper maximum ordering requires an invariant seed")
                choices = [o for o in ordered.edge_orbits() if len(o)>1]
                if not choices:
                    break
                orbit = max(choices,key=lambda o:(hint in o,len(o),not (mask>>o[0]&1)))
                e = hint if hint in orbit else orbit[0]
                axes = (*axes,e)
                comparisons = tuple(dict.fromkeys((*comparisons,*((e,f) for f in orbit if f!=e))))
            cases.append((cell,axes,comparisons,prior,spatial,sign,critical))
    energy_key = None
    if "energy_partition" in record:
        s,c,b = record["energy_partition"]
        energy_key,energy_cap = (s,c),F(b)
        require(energy_key in proper_sources,"missing energy partition source")
        cases = proper_energy_cases(inst.n,mask,cases,face,energy_key)
    else:
        cases = [(*case,None) for case in cases]
    start = (1<<(len(cases)-1).bit_length())-1
    pending = deque((start+j,*case) for j,case in enumerate(cases))
    seen,closed = set(),set()
    if journal is not None:
        for i in sorted(map(int,nodes),reverse=True):
            if "split" not in nodes[str(i)] or 2*i+1 in closed and 2*i+2 in closed:
                closed.add(i)
    added,missing = 0,0
    lower = target
    frontier = {}
    deadline = monotonic()+wall
    while pending:
        i,raw,fixed,order,prior,geometry,sign,critical,assignment = pending.popleft()
        solver_inst = replace(inst,is_stationary=True) if critical else inst
        key = str(i)
        if i in closed:
            continue
        require(i not in seen,"repeated proper fragment cell")
        seen.add(i)
        unfinished = journal is not None and key not in nodes and (stopping() or added>=limit or monotonic()>=deadline)
        if unfinished or key in nodes and "inherited_lower" in nodes[key]:
            value = inst.U
            if raw is not None:
                bounds_here = [data["energy_floor"]+F(sum(budget_minimum(t,*domain) for t,domain in
                               zip(data["table"],raw,strict=True)),BUDGET_UNIT)
                               for data in (geometry,*geometry.get("ancestors",()))]
                value = min(inst.U,max(bounds_here))
            if unfinished:
                frontier[key] = {"inherited_lower":str(value)}
                missing += 1
            else:
                require(nodes[key]=={"inherited_lower":str(value)},"open fragment cell lower bound differs")
            lower = min(lower,value)
            if cost_cover is not None and raw is not None and value<target:
                clipped = budget_support(raw,prior)
                if clipped is not None:
                    clipped = contract_geometric_budgets(clipped,geometry,order)
                if clipped is not None:
                    sources = [(v["energy_floor"],v["table"]) for v in (geometry,*geometry.get("ancestors",()))]
                    profile = frontier_energy_profile(clipped,sources,tuple(range(len(raw))))
                    cost_cover.append([i,[[str(a),str(b)] for a,b in clipped],list(map(list,order)),profile])
            continue
        graph = ColoredMoments(inst.n,mask,fixed=fixed)
        graph.fragment_bounds,graph.maximum_covers = bounds,covers
        graph.frontier_contacts = contact_frontiers
        graph.five_frontiers = proper_sources.get((5,0),())
        graph.six_frontiers = proper_sources.get((6,0),())
        graph.weighted_rank,graph.transport_forces = weighted_rank,transport_forces and critical
        graph.scaled_fragments,graph.gradient_short_cut = scaled_fragments,short_cut
        graph.unconditional_fragment_lower = F(record["root_fragment_budget"]["lower"])
        graph.prior_budget,graph.geometry_budget,graph.order = prior,geometry,order
        mark = None
        if face is not None:
            mark = (face,tuple(v for k,v in enumerate(guests) if not sign>>k&1),
                    tuple(v for k,v in enumerate(guests) if sign>>k&1))
            set_tree_mark(graph,mark,sign,marked)
            graph.split_edges = {e for e,p in enumerate(census.edges(inst.n)) if any(v in face for v in p)}
        box = raw
        if box is not None and mark is None:
            box = cover_support(inst,mask,box,short_cut,fixed)
        elif box is not None:
            box = cap_fragment_support(inst,mask,box,short_cut,fixed,mark)
            if box is not None:
                box = trilateration_support(inst,mask,box,order,simplex=True,orientation=(face,(sign,),True,True),
                                            budget=prior,oriented_equilibrium=False)
            if box is not None:
                box = cap_fragment_support(inst,mask,box,short_cut,fixed,mark)
        if box is not None:
            box = loc._clip_order(box,order)
        if box is not None:
            box = contract_geometric_budgets(box,geometry,order)
        if box is not None and covers:
            box = maximum_fragment_support(inst,mask,box,covers,bounds)
        if box is not None and covers:
            box = local_fragment_support(graph,inst,box,short_cut,{},covers,costs)
        if box is not None and proper_sources:
            box,_ = proper_frontier_support(graph,inst,box,short_cut,proper_sources)
        if box is not None and record.get("embedded_domains"):
            require(proper_sources,"unattached embedded distance cover")
            require(record["embedded_domains"] is True or record["embedded_domains"]=="ordered","unknown embedded distance cover")
            box = proper_frontier_domains(graph,inst,box,short_cut,proper_sources,ordered=record["embedded_domains"]=="ordered")
        if box is not None and assignment is not None:
            box = proper_energy_support(graph,inst,box,short_cut,energy_key,energy_cap,assignment,proper_sources)
        extents = nodes.get(key,{}).get("five_distances")
        if extents is not None:
            require(box is not None and extents,"unattached proper five-point clipping")
        if box is not None and (extents is not None or key not in nodes and weighted_rank):
            box,extents = five_distance_extents(graph,inst,box,short_cut,extents)
        box,bands = budget_domains(box,prior)
        if key not in nodes:
            require(journal is not None,"proper fragment tree has an open cell")
            if box is None:
                row = {"empty":True}
            else:
                simple = radial_budget_certificate(graph)
                floor = graph.colored_floor(solver_inst,box,simple,cap_premise=True,bands=bands)
                hint = None
                if rank_envelope or rank_only:
                    radial,value = graph.radial_rank_envelope(solver_inst,box,min(seconds,7),bands,cap_premise=True)
                    if radial is not None:
                        hint = radial.get("suggested_split")
                        if value>floor:
                            simple,floor = radial,value
                proof = None
                if floor<target and not rank_only:
                    proof = graph.construct_colored_moment(solver_inst,box,seconds=seconds,compact=True,localize=True,bands=bands,
                        forces=critical,clique_minors=True,mixed_minors=True,joint_radial=True,geometric_splits=True,rank_distances=True,
                        sparse_sextic=sparse_sextic)
                if proof is not None:
                    hint = proof.get("suggested_split") or hint
                    candidate = graph.colored_floor(solver_inst,box,proof,cap_premise=True,bands=bands)
                    if candidate>floor:
                        simple,floor = proof,candidate
                if floor>=target:
                    row = {"dual":simple,"lower":str(floor)}
                else:
                    hint = graph.branch_choice or hint
                    e,cut = (hint[0],F(hint[1])) if hint else loc._split(box)
                    gaps = [((right[0]-left[1])/(b-a),j,(left[1]+right[0])/2)
                            for j,((a,b),regions) in enumerate(zip(box,bands,strict=True)) if a<b
                            and (graph.split_edges is None or j in graph.split_edges)
                            for left,right in zip(regions,regions[1:]) if right[0]>left[1]]
                    if gaps:
                        fraction,j,pivot = max(gaps)
                        rounded = branch._dyadic_between(*box[j],pivot)
                        if fraction>=F(1,16) and rounded is not None:
                            e,cut = j,rounded
                    row = {"split":[e,str(cut)]}
                    if inst.U-floor<prior[0]*F(19,20):
                        row["budget"] = {"dual":simple,"lower":str(floor)}
                print(f"proper tree {inst.n} {mask} cell={i} exact_floor={float(floor):.9f} {next(iter(row))}",flush=True)
            nodes[key] = dict(row,five_distances=extents) if extents else row
            write_json(journal,record,level=2)
            added += 1
        row = nodes[key]
        if "five_distances" in row:
            require(extents,"empty or unattached five-point clipping")
            row = {k:v for k,v in row.items() if k!="five_distances"}
        if box is None:
            require(row=={"empty":True},"wrong empty proper fragment case")
        elif "split" in row:
            require(set(row)<={"split","budget"},"ambiguous proper fragment split")
            if "budget" in row:
                data = {}
                prior = conditional_moment_budget(graph,solver_inst,box,row["budget"],bands,data,cap_premise=True)
                data["ancestors"] = geometric_ancestors(geometry)
                geometry = data
            e,cut = row["split"]
            children = colored_children(mask,box,fixed,order,e,F(cut),True,marked_face=mark,n=inst.n)
            pending.extend((2*i+j+1,child,axes,comparison,prior,geometry,sign,critical,assignment)
                           for j,(child,axes,comparison) in enumerate(children))
        else:
            require(set(row)=={"dual","lower"},"invalid proper fragment leaf")
            if journal is None:
                floor = graph.colored_floor(solver_inst,box,row["dual"],cap_premise=True,bands=bands)
                require(floor>=target and str(floor)==row["lower"],"proper fragment leaf remains below target")
    if journal is None:
        require(seen==set(map(int,nodes)) and not missing,"unreachable or incomplete proper tree")
    return missing,lower,frontier


def proper_fragment_tree(inst,mask,short_cut,args):
    tag = "proper_face_tree" if args.proper_face else "proper_tree"
    if args.ordered_axes:
        tag = f"ordered{args.ordered_axes}_"+tag
    if args.proper_boundary:
        tag = "boundary_"+tag
    if args.rank_envelope_only or args.resume_radial_tree:
        tag = "radial_"+tag
    if args.fragment_tree_costs:
        tag = "embedded_"+tag
    if args.fragment_frontier_domains:
        tag = "domains_"+tag
    if args.fragment_energy_partition:
        level = args.fragment_energy_level
        tag = ("energy_" if level is None else f"energy{level.numerator}_{level.denominator}_")+tag
    plain = CHECKPOINTS/f"{tag}_{inst.n}_{mask}_{inst.U.numerator}_{inst.U.denominator}.json.gz"
    if args.proper_floor is not None:
        tag = f"floor{args.proper_floor.numerator}_{args.proper_floor.denominator}_"+tag
    path = CHECKPOINTS/f"{tag}_{inst.n}_{mask}_{inst.U.numerator}_{inst.U.denominator}.json.gz"
    if path.is_file():
        record = read_json(path)
    elif args.proper_floor is not None and plain.is_file():
        record = dict(read_json(plain),target_floor=str(args.proper_floor))
        write_json(path,record)
    else:
        sources = [read_json(p) for p in CHECKPOINTS.glob(f"moment_{inst.n}_{mask}_capped*.json.gz")]
        eligible = [r for r in sources if r.get("cap")==str(inst.U) and (inst.n==5 or r.get("fragment_support") is not None)
                    and r.get("dual") is not None]
        require(eligible,"proper tree requires a capped root with smaller fragment bounds")
        source = max(eligible,key=lambda r:F(r["lower"]))
        record = {k:source[k] for k in ("size","mask","cap","coordinates","fragment_support") if k in source}
        if inst.n==5 and not args.proper_face and not args.proper_boundary:
            covers = [read_json(p) for p in CHECKPOINTS.glob(f"moment_5_{mask}_max_cover*.json.gz")]
            matching = [r for r in covers if r["cap"]==str(inst.U) and r["coordinates"]==source["coordinates"] and
                        r["cover"]["root_normalization"] is False and not r.get("nested_maxima")]
            if matching:
                record["initial_cover"] = max(matching,key=lambda r:F(r["lower"]))["cover"]
        record.update(dual=None,proper_tree={},nested_maxima=selected_maximum_covers(mask,inst.n),
                      root_fragment_budget=read_json(CHECKPOINTS/f"moment_{inst.n}_{mask}.json.gz"))
        if args.fragment_tree_costs:
            record["proper_fragment_trees"] = selected_proper_frontiers(mask,inst.n)
            if args.fragment_frontier_domains and record["proper_fragment_trees"]:
                record["embedded_domains"] = "ordered" if args.ordered_axes else True
            if args.fragment_energy_partition:
                sources = proper_frontier_data(ARCHIVES,record["proper_fragment_trees"])
                require((5,0) in sources,"five-point energy partition requires its distance cover")
                maximum = max(c for c,_,_ in sources[5,0])
                level = maximum if args.fragment_energy_level is None else args.fragment_energy_level
                require(level<=maximum,"requested energy threshold exceeds its embedded fragment covers")
                record["energy_partition"] = [5,0,str(level)]
        if args.proper_floor is not None:
            record["target_floor"] = str(args.proper_floor)
        if args.ordered_axes:
            record["ordered_steps"] = args.ordered_axes
        if args.proper_boundary:
            record["minimizer_boundaries"] = True
        if args.proper_face:
            face = max(combinations(range(inst.n),3),key=lambda f:len(face_guests(mask,f,inst.n)))
            require(len(face_guests(mask,face,inst.n))>=2,"no suitable proper fragment face")
            marked = {}
            for src in CHECKPOINTS.glob("face5_*.json.gz"):
                row = read_json(src)
                key = row["weak"],row["sign"],row["mode"]
                if key not in marked or F(row["lower"])>F(marked[key]["lower"]):
                    marked[key] = row
            record.update(proper_face=list(face),marked_fragments=list(marked.values()))
        write_json(path,record)
    bounds = dict(table_bounds()) if "fragment_support" in record else None
    for size,code,*rev in record.get("fragment_support",()):
        fragment = read_json(fragment_moment_path(ARCHIVES,size,code,*rev))
        bounds[size,code] = max(bounds[size,code],F(fragment["lower"]))
    raw = cap_fragment_root_box(inst,mask,symmetric_support(inst,mask,short_cut),short_cut,bounds)
    model = cap_fragment_geometry(inst,mask,raw,bounds)
    orbits = {o[0]:o for o in ColoredMoments(inst.n,mask).edge_orbits()}
    for e,sign,proof in record["coordinates"]:
        objective = {model.variables["s"][e]:sign}
        value = sdp.certificate_bound(model,proof,objective)
        raw = cap_edge_bound(raw,orbits[e],sign,None if proof["farkas"] else value)
    cover = None if record.get("minimizer_boundaries") else []
    remaining,lower,frontier = proper_tree_walk(inst,mask,short_cut,raw,bounds,record,ARCHIVES,journal=path,
                                                seconds=args.seconds_per_node,limit=args.nodes,wall=args.graph_seconds,
                                                rank_envelope=args.rank_envelope,rank_only=args.rank_envelope_only,
                                                weighted_rank=args.weighted_rank,transport_forces=args.transport_forces,
                                                scaled_fragments=args.scaled_fragments,cost_cover=cover,sparse_sextic=args.sparse_sextic)
    print(f"proper tree {inst.n} {mask} nodes={len(record['proper_tree'])} open={remaining} global_floor={float(lower):.9f}",flush=True)
    dest = CHECKPOINTS/f"moment_{inst.n}_{mask}_{tag}_{inst.U.numerator}_{inst.U.denominator}.json.gz"
    previous = read_json(dest) if dest.is_file() else {}
    if not previous or lower>F(previous["lower"]) or lower==F(previous["lower"]) and cover is not None:
        extra = {"frontier_costs":sorted(cover)} if cover is not None else {}
        write_json(dest,dict(record,proper_tree=record["proper_tree"]|frontier,lower=str(lower),**extra))


def fragment_cover(inst,mask,short_cut,seconds,segments,backend,localize=False,cell=None,interior_cuts=None,maximum=False,nested=False,
                   weak_maximum=False):
    candidates = [read_json(p) for p in CHECKPOINTS.glob(f"moment_{inst.n}_{mask}_capped*.json.gz")]
    matching = [row for row in candidates if row.get("cap")==str(inst.U) and row["dual"] is not None]
    require(matching,"missing capped root template")
    record = max(matching,key=lambda row:F(row["lower"]))
    require(record.get("cap")==str(inst.U) and record["dual"] is not None,"missing capped root template")
    graph = ColoredMoments(inst.n,mask)
    bounds = None
    if "fragment_support" in record:
        bounds = dict(table_bounds())
        for s,c,*revision in record["fragment_support"]:
            source = read_json(fragment_moment_path(ARCHIVES,s,c,*revision))
            bounds[s,c] = max(bounds[s,c],F(source["lower"]))
    box = cap_fragment_root_box(inst,mask,symmetric_support(inst,mask,short_cut),short_cut,bounds)
    model = cap_fragment_geometry(inst,mask,box,bounds)
    orbits = {o[0]:o for o in graph.edge_orbits()}
    for e,sign,proof in record["coordinates"]:
        bound = sdp.certificate_bound(model,proof,{model.variables["s"][e]:sign})
        require(not proof["farkas"],"unnecessary cover of an empty fragment")
        box = cap_edge_bound(box,orbits[e],sign,bound)
    fixed = [e for e,o in orbits.items() if len(o)==1 and box[e][1]>box[e][0]]
    if weak_maximum:
        require(maximum and mask,"weak maximum requires a weak edge")
        e = max((e for e in orbits if mask>>e&1),key=lambda i:(len(orbits[i]),box[i][1]-box[i][0]))
    elif maximum:
        e = max(orbits,key=lambda i:(len(orbits[i]),box[i][1]-box[i][0]))
    elif fixed:
        e = max(fixed, key=lambda i:box[i][1]-box[i][0])
    else:
        e = max(orbits, key=lambda i:(box[i][1]-box[i][0])/len(orbits[i]))
    graph = ColoredMoments(inst.n,mask,fixed=(e,))
    graph.fragment_bounds = bounds
    if maximum:
        graph.order = tuple((e,f) for f in orbits[e] if f!=e)
    nested_sources = []
    budget_source = None
    if nested:
        require(maximum and inst.n>5 and bounds is not None,"nested maximum cover needs proper fragment bounds")
        nested_sources = selected_maximum_covers(mask,inst.n)
        graph.maximum_covers = maximum_cover_data(ARCHIVES,nested_sources)
        require(graph.maximum_covers,"nested coverage has no smaller maximum profiles")
        source_path = CHECKPOINTS/f"moment_{inst.n}_{mask}.json.gz"
        if source_path.is_file():
            source = read_json(source_path)
            if set(source)=={"size","mask","dual","lower"} and source["dual"]["degree"]==4 and F(source["lower"])<=inst.U:
                attach_fragment_root_budget(graph,inst,short_cut,source)
                budget_source = source
    lo,hi = box[e]
    cuts = [lo+(hi-lo)*F(i,segments) for i in range(segments+1)]
    if interior_cuts:
        cuts = [lo,*interior_cuts,hi]
        require(len(cuts)==segments+1 and all(a<b for a,b in zip(cuts,cuts[1:])), "invalid moment cover cuts")
    full = backend=="dsdp" or maximum
    normalization = None if full else box
    mode = "_".join([backend,*(f"{q.numerator}_{q.denominator}" for q in interior_cuts or ())])
    if maximum:
        mode += "_maximum"
    dest = CHECKPOINTS / f"moment_{inst.n}_{mask}_{'max_' if maximum else ''}cover.json.gz"
    if maximum and (inst.U>=0 or dest.exists() and read_json(dest)["cap"]!=str(inst.U)):
        dest = dest.with_name(f"moment_{inst.n}_{mask}_max_cover_cap{inst.U.numerator}_{inst.U.denominator}.json.gz")
    if weak_maximum:
        dest = dest.with_name(dest.name.replace(".json.gz","_weak.json.gz"))
        mode += "_weak"
    outer_leaves = {}
    if nested:
        if dest.is_file():
            coarse = read_json(dest)
            outer = coarse["cover"]
            if (coarse["cap"]==record["cap"] and coarse["coordinates"]==record["coordinates"] and
                    coarse.get("fragment_support")==record.get("fragment_support") and outer.get("maximum") is True and
                    outer["edge"]==e and outer.get("root_normalization") is False):
                endpoints = list(map(F,outer["cuts"]))
                outer_leaves = dict(zip(zip(endpoints,endpoints[1:]),outer["leaves"],strict=True))
        dest = dest.with_name(dest.name.replace(".json.gz","_nested.json.gz"))
        mode += "_nested"
    old_cover = read_json(dest) if dest.exists() else {}
    reuse = {}
    if (old_cover.get("cap")==record["cap"] and old_cover.get("coordinates")==record["coordinates"]
            and old_cover.get("nested_maxima",[])==nested_sources
            and (not nested or old_cover.get("nested_contraction") is True)
            and old_cover.get("root_fragment_budget")==budget_source
            and (old:=old_cover.get("cover",{})).get("edge")==e and old.get("root_normalization",True)==(not full)):
        endpoints = list(map(F,old["cuts"]))
        reuse = dict(zip(zip(endpoints,endpoints[1:]),old["leaves"],strict=True))
    leaves = []
    floor = inst.U
    cover_graph = graph
    for i,(a,b) in enumerate(zip(cuts,cuts[1:])):
        if stopping():
            return
        if cell is not None and i!=cell:
            continue
        broad = outer_leaves.get((a,b))
        if broad is not None and (broad["floor"] is None or F(broad["floor"])>=inst.U):
            leaves.append(dict(broad,outer_only=True))
            print(f"cover mask={mask} cell={i+1}/{segments} already above cap on the outer box",flush=True)
            continue
        leaf_path = CHECKPOINTS / f"cap_cover_{mode}_{int(localize)}_{inst.n}_{mask}_{inst.U.numerator}_{inst.U.denominator}_{e}_{segments}_{i}.json.gz"
        leaf_box = fragment_cover_box(inst,mask,box,short_cut,e,orbits[e],a,b,maximum)
        if nested:
            graph = copy(cover_graph)
            graph.local_fragment_floors = {}
            if leaf_box is not None and graph.geometry_budget is not None:
                leaf_box = contract_geometric_budgets(leaf_box,graph.geometry_budget,graph.order)
            if leaf_box is not None:
                leaf_box = maximum_fragment_support(inst,mask,leaf_box,graph.maximum_covers,bounds)
            if leaf_box is not None:
                leaf_box = local_fragment_support(graph,inst,leaf_box,short_cut,{},graph.maximum_covers)
        previous = reuse.get((a,b),{})
        if leaf_path.exists():
            saved = read_json(leaf_path)
            if not nested:
                previous = saved
            elif saved.get("nested_contraction") is True and saved.get("nested_maxima")==nested_sources and saved.get("budget_lower")==(
                    budget_source["lower"] if budget_source is not None else None):
                previous = saved["leaf"]
        if (nested and budget_source and previous.get("floor") is not None and
                F(previous["floor"])<F(budget_source["lower"])-F(1,32)):
            previous = {}
        if leaf_box is not None and previous.get("dual") is not None:
            dual = previous["dual"]
            value = graph.colored_floor(inst,leaf_box,dual,normalization=normalization,cap_premise=True)
            leaf = {"dual":dual,"floor":str(value)}
        elif leaf_box is not None:
            dual = graph.construct_colored_moment(inst,leaf_box,seconds=seconds,
                                                  template=None if full else record["dual"],backend=backend,normalization=normalization,
                                                  localize=localize,compact=full and len(orbits[e])>1,
                                                  clique_minors=maximum,joint_radial=maximum,rank_distances=maximum,mixed_minors=nested)
            if dual is None and graph.geometry_budget is not None:
                dual = radial_budget_certificate(graph)
            if dual is None:
                print(f"cover mask={mask} cell={i+1}/{segments} has no dual",flush=True)
                return
            lower = graph.colored_floor(inst,leaf_box,dual,normalization=normalization,cap_premise=True)
            if graph.geometry_budget is not None and lower<inst.U:
                simple = radial_budget_certificate(graph)
                source_floor = graph.colored_floor(inst,leaf_box,simple,cap_premise=True)
                if source_floor>lower:
                    dual,lower = simple,source_floor
            leaf = {"floor":str(lower),"dual":dual}
            write_json(leaf_path,{"nested_maxima":nested_sources,"nested_contraction":True,"budget_lower":budget_source["lower"] if budget_source else None,"leaf":leaf}
                       if nested else leaf)
        else:
            leaf = {"floor":None,"dual":None}
            write_json(leaf_path,{"nested_maxima":nested_sources,"nested_contraction":True,"budget_lower":budget_source["lower"] if budget_source else None,"leaf":leaf}
                       if nested else leaf)
        if broad is not None and leaf["floor"] is not None and F(broad["floor"])>F(leaf["floor"]):
            leaf = dict(broad,outer_only=True)
        if leaf["floor"] is not None:
            floor = min(floor,F(leaf["floor"]))
        leaves.append(leaf)
        print(f"cover mask={mask} edge={e} cell={i+1}/{segments} floor=" +
              str(None if leaf["floor"] is None else base.round_down(F(leaf["floor"]))),flush=True)
    if cell is not None:
        return
    if floor > F(record["lower"]) and (not dest.exists() or F(read_json(dest)["lower"])<floor):
        write_json(dest, dict(record,dual=None,lower=str(floor),**({"nested_maxima":nested_sources,"nested_contraction":True} if nested else {}),
                              **({"root_fragment_budget":budget_source} if budget_source is not None else {}),
                              cover={"edge":e,"cuts":list(map(str,cuts)),"leaves":leaves,"root_normalization":not full,
                                     **({"maximum":True} if maximum else {})}))


def fragment_floor_rows(mask, bounds):
    for size, code, edges in induced(N, mask, SIZES):
        floor = bounds[size, code]
        if floor is not None:
            yield edges, floor


def pair_energy_box(mask,box):
    intervals = []
    for e,(a,b) in enumerate(box):
        l,h = POTENTIAL.energy_range(a,b)
        weak = mask>>e&1
        intervals.append((max(l,-TAU if weak else -1),min(h,0 if weak else -TAU)))
    return intervals


def energy_extent_box(inst,graph,box,bounds,receipts):
    rows = list(fragment_floor_rows(graph.mask,bounds))
    orbits = {o[0]:o for o in graph.edge_orbits()}
    values = pair_energy_box(graph.mask,box)
    if any(l>h for l,h in values):
        return None
    result = list(box)
    for e,sign,ceiling,weights in receipts:
        require(type(e) is int and e in orbits and sign in (-1,1) and type(ceiling) is int and ceiling>=0,
                "invalid edge energy objective")
        scale = 1<<32
        residual = [ceiling]*len(box)
        residual[e] += sign*scale
        constant = -ceiling*inst.U
        for i,w in weights:
            require(type(i) is int and 0<=i<len(rows) and type(w) is int and w>=0,"invalid fragment energy weight")
            edges,floor = rows[i]
            constant += w*floor
            for f in edges:
                residual[f] -= w
        lower = (constant+sum(w*v[w<0] for w,v in zip(residual,values,strict=True)))/scale
        if sign==1 and lower>values[e][1] or sign==-1 and -lower<values[e][0]:
            return None
        a,b = result[e]
        if sign==-1 and lower>0:
            level = min(F(4095,4096),F((lower*4096).__floor__(),4096))
            if level:
                l,h = base.radial_sublevel(POTENTIAL,level)
                a,b = max(a,l),min(b,h)
        elif sign==1 and graph.mask>>e&1 and -1<lower<0:
            level = F((-lower*4096).__ceil__(),4096)
            if level<1:
                long = morse_color_roots(level)[1]
                a = max(a,long.bounds()[0]**2)
        if a>b:
            return None
        for f in orbits[e]:
            result[f] = (a,b)
    return tuple(result)


def propose_energy_extents(inst,graph,box,bounds):
    import numpy as np
    from scipy.optimize import OptimizeWarning,linprog

    rows = list(fragment_floor_rows(graph.mask,bounds))
    A = np.zeros((len(rows)+1,len(box)))
    rhs = []
    for i,(edges,floor) in enumerate(rows):
        A[i,list(edges)] = -1.
        rhs.append(-float(floor))
    A[-1] = 1.
    rhs.append(float(inst.U))
    intervals = pair_energy_box(graph.mask,box)
    receipts = []
    if any(a>b for a,b in intervals):
        return receipts
    for orbit in graph.edge_orbits():
        e = orbit[0]
        for sign in ((-1,1) if graph.mask>>e&1 else (-1,)):
            c = np.zeros(len(box))
            c[e] = sign
            with catch_warnings():
                filterwarnings("ignore",message="Unrecognized options detected",category=OptimizeWarning)
                lp = linprog(c,A_ub=A,b_ub=rhs,bounds=intervals,options={"threads":1})
            if not lp.success or lp.fun<=sign*float(intervals[e][sign<0])+1.e-7:
                continue
            weights = [max(0,round(-v*(1<<32))) for v in lp.ineqlin.marginals]
            row = [e,sign,weights[-1],[[i,w] for i,w in enumerate(weights[:-1]) if w]]
            if energy_extent_box(inst,graph,box,bounds,[row])!=box:
                receipts.append(row)
    return receipts


def combined_fragment_floor(mask, bounds, weights):
    # Each lambda times a lower bound can be subtracted from the objective.
    # What remains is a sum of signed pair energies with known scalar ranges.
    rows = list(fragment_floor_rows(mask, bounds))
    residual = [F(1)] * comb(N, 2)
    lower = F(0)
    for index, numerator in weights:
        require(type(index) is int and 0 <= index < len(rows) and
                type(numerator) is int and numerator >= 0, "invalid fragment packing multiplier")
        edges, floor = rows[index]
        weight = F(numerator, 1 << 32)
        lower += weight * floor
        for edge in edges:
            residual[edge] -= weight
    for e, weight in enumerate(residual):
        if mask >> e & 1:
            lower += -TAU * max(weight, 0)
        else:
            lower -= max(weight, 0) + TAU * min(weight, 0)
    return lower


FACE_WEIGHTS = ((F(1),F(1),F(1)),(F(1,10),F(1,4),F(1)),(F(0),F(1),F(0)),
                (F(0),F(1),F(1)),(F(1,2),F(1),F(1,2)))


def marked_five(inst,weak,sign,mode):
    require(weak in (0,1) and sign in (-1,1) and type(mode) is int and 0<=mode<len(FACE_WEIGHTS),
            "invalid marked fragment")
    graph = ColoredMoments(5,weak<<9,fixed=(9,))
    graph.face_sign = sign
    anchor,arm,guest = FACE_WEIGHTS[mode]
    graph.edge_objective = tuple(anchor if j<3 else guest if i>=3 else arm for i,j in census.edges(5))
    return replace(inst,n=5,is_stationary=False),graph


def face_fragment_sweep(inst,short_cut,seconds,degree=4,compact=True,modes=None):
    for mode in modes or range(len(FACE_WEIGHTS)):
        for weak,sign in product((0,1),(-1,1)):
            if stopping():
                return
            path = CHECKPOINTS/f"face5_{weak}_{sign}_{mode}_{degree}_{int(compact)}.json.gz"
            if path.exists():
                continue
            child,graph = marked_five(inst,weak,sign,mode)
            box = symmetric_support(child,graph.mask,short_cut)
            proof = graph.construct_colored_moment(child,box,seconds=seconds,compact=compact,extended=degree==6)
            if proof is not None:
                floor = graph.colored_floor(child,box,proof)
                write_json(path,dict(weak=weak,sign=sign,mode=mode,lower=str(floor),dual=proof))
                print(f"marked five weak={weak} sign={sign} weights={mode} lower={float(floor):.9f}",flush=True)


def face_fragment_rows(mask,face,guests,bits,records,n=N):
    pairs = census.edges(n)
    def edge(i,j):
        return pairs.index(tuple(sorted((i,j))))
    for u,v in combinations(range(len(guests)),2):
        i,j = guests[u],guests[v]
        e = edge(i,j)
        weak,sign = mask>>e&1, -1 if ((bits>>u)^(bits>>v))&1 else 1
        indices = [edge(a,b) for a,b in combinations((*face,i,j),2)]
        for mode in range(len(FACE_WEIGHTS)):
            key = (weak,sign,mode)
            if key not in records:
                continue
            anchor,arm,guest = FACE_WEIGHTS[mode]
            terms = {k:(anchor if b<3 else guest if a>=3 else arm)
                     for (a,b),k in zip(census.edges(5),indices,strict=True)}
            yield terms,records[key],key


def face_guests(mask,face,n=N):
    pairs = census.edges(n)
    require(len(face)==3 and sorted(set(face))==list(face) and all(type(i) is int and 0<=i<n for i in face),
            "invalid marked anchor triangle")
    def strong(i,j):
        return not(mask>>pairs.index(tuple(sorted((i,j))))&1)
    if not all(strong(i,j) for i,j in combinations(face,2)):
        return []
    return [v for v in range(n) if v not in face and all(strong(v,i) for i in face)]


ENERGY_GRID_UNIT = 1<<30


def cost_energy_hulls(mask,table):
    hulls = []
    cache = {}
    for e,(a,b,costs) in enumerate(table):
        weak = mask>>e&1
        key = a,b,weak,costs
        if key not in cache:
            points = marginal_grid(a,b)[0]
            require(len(points)==len(costs)+1,"incompatible radial cost and energy grids")
            cloud = {}
            for j,cost in enumerate(costs):
                lv,hv = (points[k][1] for k in (j,j+1))
                low = min(lv.lo,hv.lo)
                if a+(b-a)*F(j,len(costs))<=1<=a+(b-a)*F(j+1,len(costs)):
                    low = -lv.unit
                low = max(low,-lv.unit) if not weak else max(low,(-TAU*lv.unit).__floor__())
                high = max(lv.hi,hv.hi)
                if not weak:
                    high = min(high,(-TAU*lv.unit).__ceil__())
                if low>high:
                    continue
                for x in (low*ENERGY_GRID_UNIT//lv.unit,-(-high*ENERGY_GRID_UNIT//lv.unit)):
                    cloud[x] = min(cloud.get(x,cost),cost)
            hull = []
            for x,y in sorted(cloud.items()):
                while len(hull)>=2:
                    (u,v),(s,t) = hull[-2:]
                    if (s-u)*(y-t)>(t-v)*(x-s):
                        break
                    hull.pop()
                hull.append((x,y))
            require(hull,"empty marked cost-energy marginal")
            cache[key] = hull
        hulls.append(cache[key])
    return hulls


def marked_budget_dual(inst,constraints,hulls,terms,mu):
    scale = 1<<24
    require(type(mu) is int and mu>=0,"invalid energy sublevel multiplier")
    coefficients = [F(mu,scale)]*len(hulls)
    floor = -coefficients[0]*inst.U
    for i,numerator in terms:
        require(type(i) is int and 0<=i<len(constraints) and type(numerator) is int and numerator>=0,
                "invalid weighted fragment multiplier")
        row,value,_ = constraints[i]
        w = F(numerator,scale)
        floor += w*value
        for e,a in row.items():
            coefficients[e] -= w*a
    for coefficient,hull in zip(coefficients,hulls,strict=True):
        floor += min(F(y,BUDGET_UNIT)+coefficient*F(x,ENERGY_GRID_UNIT) for x,y in hull)
    return floor


def propose_marked_budget(inst,constraints,hulls):
    import numpy as np
    from scipy.optimize import OptimizeWarning,linprog
    m = len(hulls)
    rows,rhs = [],[]
    for terms,value,_ in constraints:
        row = np.zeros(2*m+1)
        for e,v in terms.items():
            row[e] = -float(v)
        row[-1] = -1
        rows.append(row)
        rhs.append(-float(value))
    row = np.zeros(2*m+1)
    row[:m],row[-1] = 1,-1
    rows.append(row)
    rhs.append(float(inst.U))
    for e,hull in enumerate(hulls):
        if len(hull)==1:
            row = np.zeros(2*m+1)
            row[m+e] = -1
            rows.append(row)
            rhs.append(-hull[0][1]/BUDGET_UNIT)
        for (x,y),(z,t) in zip(hull,hull[1:]):
            slope = (t-y)*ENERGY_GRID_UNIT/((z-x)*BUDGET_UNIT)
            row = np.zeros(2*m+1)
            row[e],row[m+e] = slope,-1
            rows.append(row)
            rhs.append(slope*x/ENERGY_GRID_UNIT-y/BUDGET_UNIT)
    ranges = [(h[0][0]/ENERGY_GRID_UNIT,h[-1][0]/ENERGY_GRID_UNIT) for h in hulls]
    with catch_warnings():
        filterwarnings("ignore",message="Unrecognized options detected",category=OptimizeWarning)
        lp = linprog([0]*m+[1]*m+[256],A_ub=rows,b_ub=rhs,bounds=ranges+[(0,None)]*(m+1),options={"threads":1})
    if not lp.success:
        return None
    dual = [max(0,round(-v*(1<<24))) for v in lp.ineqlin.marginals[:len(constraints)+1]]
    return [[i,v] for i,v in enumerate(dual[:-1]) if v],dual[-1]


def marked_case_rows(mask,face,bits,bounds,records):
    constraints = [(dict.fromkeys(edges,F(1)),floor,None) for edges,floor in fragment_floor_rows(mask,bounds)]
    if face:
        guests = face_guests(mask,face)
        constraints.extend(face_fragment_rows(mask,face,guests,bits,records))
    return constraints


def marked_fragment_floor(inst,short_cut,row):
    child,graph = marked_five(inst,row["weak"],row["sign"],row["mode"])
    box = symmetric_support(child,graph.mask,short_cut)
    lower = graph.colored_floor(child,box,row["dual"])
    require(str(lower)==row["lower"],"marked fragment bound differs")
    return lower


def select_marked_pair(mask,hint):
    pairs = census.edges(N)
    group = ColoredMoments(N,mask).group()
    candidates = []
    for face in combinations(range(N),3):
        triangle = {pairs.index(p) for p in combinations(face,2)}
        for guests in combinations(face_guests(mask,face),2):
            e = pairs.index(guests)
            symmetry = sum(p[e]==e and {p[f] for f in triangle}==triangle for p in group)
            candidates.append(((mask>>e&1,symmetry,hint==e),face,guests))
    return max(candidates)[1:] if candidates else None


def tree_mark(mask,tree):
    if "marked_face" not in tree:
        return None
    face,guests = map(tuple,tree["marked_face"])
    common = face_guests(mask,face)
    eligible = tuple(v for v in range(N) if v not in face) if tree.get("all_heights") is True else common
    require((2<=len(guests)<=N-3 if tree.get("height_partition") is True else len(guests)==2)
            and list(guests)==sorted(set(guests)) and all(v in eligible for v in guests)
            and not tree.get("diameter_bins") and not tree.get("ordered_axes"),"invalid marked tree domain")
    return face,guests


def moment_tree_domains(mask,raw,tree):
    mark = tree_mark(mask,tree)
    if mark is not None and tree.get("height_partition") is True:
        face,guests = mark
        pairs = census.edges(N)
        triangle = {pairs.index(p) for p in combinations(face,2)}
        actions = []
        for p in ColoredMoments(N,mask).group():
            if {p[e] for e in triangle}!=triangle:
                continue
            image = [next(w for w in pairs[p[pairs.index(tuple(sorted((face[0],v))))]] if w not in face) for v in guests]
            if set(image)==set(guests):
                actions.append([guests.index(w) for w in image])
        top = (1<<len(guests))-1
        def canonical(bits):
            images = [sum(((bits>>i)&1)<<j for i,j in enumerate(p)) for p in actions]
            return min(min(v,top^v) for v in images)
        # Reflection flips every height. Graph relabelings that preserve the
        # anchors and marked guests also preserve their orientation products.
        cases = sorted({canonical(i) for i in range(1<<(len(guests)-1))})
        first = (1<<(len(cases)-1).bit_length())-1
        return [(first+i,raw,(),(),bits) for i,bits in enumerate(cases)]
    if mark is not None:
        return [(1,raw,(),(),1),(2,raw,(),(),-1)]
    return [(*entry,None) for entry in colored_tree_roots(mask,raw,tree.get("diameter_bins",0),
                                                         tree.get("ordered_axes",()))]


@lru_cache(maxsize=8192)
def shell_energy_virial(a,b,h):
    lo,hi = F((4096*a).__floor__(),4096),F((4096*b).__ceil__(),4096)
    if lo==hi:
        q = Interval.rational(lo)
        return (POTENTIAL.energy_interval(q)+h*POTENTIAL.virial_interval(q)).bounds()[0]
    return marginal_floor(lo,hi,(F(0),),F(1),h)


def physical_shell_counts(mask,box,cut):
    """Exclude shell cardinalities by exact energy under the stationary dilation identity."""
    strong = [e for e in range(len(box)) if not (mask>>e&1)]
    forced = tuple(e for e in strong if box[e][0]>cut)
    free = tuple(e for e in strong if box[e][0]<=cut<=box[e][1])
    possible = set(range(len(free)+1))
    for h in (F(0),F(-1,8),F(-1,4),F(-1,2),F(-1),F(1,4),F(1,2)):
        base = sum(shell_energy_virial(a,b,h) for e,(a,b) in enumerate(box) if e not in free)
        changes = []
        for e in free:
            a,b = box[e]
            low = shell_energy_virial(a,cut,h)
            base += low
            changes.append(shell_energy_virial(cut,b,h)-low)
        changes.sort()
        for k in range(len(changes)+1):
            if base>UPPER:
                possible.discard(k)
            if k<len(changes):
                base += changes[k]
    return strong,forced,free,sorted(possible)


def physical_shell_domains(mask,raw,cut,prior):
    clipped = budget_support(raw,prior)
    if clipped is None:
        return []
    strong,forced,free,counts = physical_shell_counts(mask,clipped,cut)
    actions = ColoredMoments(N,mask).group()
    cells = []
    for k in counts:
        for chosen in combinations(free,k):
            high = tuple(sorted((*forced,*chosen)))
            if any(tuple(sorted(p[e] for e in high))<high for p in actions):
                continue
            low = tuple(e for e in strong if e not in high)
            box = list(clipped)
            for e in high:
                box[e] = max(cut,box[e][0]),box[e][1]
            for e in low:
                box[e] = box[e][0],min(cut,box[e][1])
            cells.append((tuple(box),min((high,low),key=len),(),None,prior))
    if not cells:
        return []
    start = (1<<(len(cells)-1).bit_length())-1
    return [(start+j,*cell) for j,cell in enumerate(cells)]


def small_determinant(a):
    if len(a)==1:
        return a[0][0]
    if len(a)==2:
        return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    x,y,z = a
    return (x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])
            +x[2]*(y[0]*z[1]-y[1]*z[0]))


def stationary_star_possible(box,vertex):
    """Necessary convex-hull condition for one stationary vertex with signed incident forces."""
    pairs = census.edges(N)
    neighbors = []
    index = {p:k for k,p in enumerate(pairs)}
    for j in range(N):
        if j==vertex:
            continue
        a,b = box[index[min(vertex,j),max(vertex,j)]]
        if a<1<b:
            return True
        if a!=1 or b!=1:
            neighbors.append((j,a,b,1 if b<=1 else -1))
    if not any(a>1 or b<1 for j,a,b,s in neighbors):
        return True
    # At a stationary vertex the signed neighbor vectors sum to zero
    # with nonnegative coefficients |gamma|, at least one nonzero.
    # In R^3 an origin-containing convex hull has a witness of size <=4.
    gram = []
    for i,a,b,s in neighbors:
        row = []
        for j,l,h,t in neighbors:
            if i==j:
                value = 2*a
            else:
                left,right = box[index[min(i,j),max(i,j)]]
                value = a+l-right if s==t else left-b-h
            row.append((value*4096).__floor__())
        gram.append(row)
    for count in range(1,min(4,len(gram))+1):
        for vertices in combinations(range(len(gram)),count):
            i,*others = vertices
            c = gram[i][i]
            if c<=0:
                return True
            if not others or all(gram[k][l]>=0 for k,l in combinations(vertices,2)):
                continue
            # Minimize the lower quadratic form on this simplex. A
            # non-isolated minimum with singular tangent Hessian also occurs
            # on a smaller face, already examined.
            g = [gram[k][i]-c for k in others]
            H = [[gram[k][l]-gram[k][i]-gram[i][l]+c for l in others] for k in others]
            if H[0][0]<=0 or len(H)>1 and H[0][0]*H[1][1]<=H[0][1]**2:
                continue
            det = small_determinant(H)
            if det<=0:
                continue
            numerators = [small_determinant([[(-g[k] if j==axis else v) for j,v in enumerate(row)]
                                             for k,row in enumerate(H)]) for axis in range(len(H))]
            if min(numerators)>=0 and sum(numerators)<=det and c*det+sum(a*b for a,b in zip(g,numerators))<=0:
                return True
    return False


def signed_force_support(graph,inst,box,short_cut):
    require(inst.is_stationary and inst.n==N,"signed force hull requires the stationary parent")
    out = list(box)
    pairs = census.edges(N)
    for vertex in range(N):
        crossing = [e for e,p in enumerate(pairs) if vertex in p and out[e][0]<1<out[e][1]]
        if len(crossing)>2:
            continue
        feasible = []
        for sides in product((False,True),repeat=len(crossing)):
            trial = list(out)
            for e,high in zip(crossing,sides,strict=True):
                a,b = out[e]
                trial[e] = (F(1),b) if high else (a,F(1))
            if stationary_star_possible(trial,vertex):
                feasible.append(sides)
        if not feasible:
            return None
        for j,e in enumerate(crossing):
            a,b = out[e]
            if all(s[j] for s in feasible):
                out[e] = F(1),b
            elif all(not s[j] for s in feasible):
                out[e] = a,F(1)
    if tuple(out)==box:
        return box
    clipped = loc._clip_order(tuple(out),graph.order)
    return None if clipped is None else cap_fragment_support(inst,graph.mask,clipped,short_cut,graph.fixed,graph.marked_face)


def star_shell_domains(mask,raw,vertex,cut,prior):
    require(type(vertex) is int and 0<=vertex<N and cut>0,"invalid incident shell")
    root = budget_support(raw,prior)
    if root is None:
        return []
    edges = [e for e,p in enumerate(census.edges(N)) if vertex in p and not (mask>>e&1) and root[e][0]<cut<root[e][1]]
    group = ColoredMoments(N,mask).group()
    unique = set()
    for choices in product((False,True),repeat=len(edges)):
        cell = list(root)
        for e,high in zip(edges,choices,strict=True):
            a,b = cell[e]
            cell[e] = (cut,b) if high else (a,cut)
        cell = budget_support(tuple(cell),prior)
        if cell is not None and stationary_star_possible(cell,vertex):
            cell = tuple((a,b) if a<b else (max(l,a-F(1,4096)),min(h,b+F(1,4096)))
                         for (a,b),(l,h) in zip(cell,raw,strict=True))
            unique.add(min(tuple(cell[e] for e in p) for p in group))
    roots = []
    first = (1<<(len(unique)-1).bit_length())-1
    for j,cell in enumerate(sorted(unique)):
        fixed = []
        stabilizer = group
        while True:
            bad = [p for p in stabilizer if any(cell[e]!=cell[f] for e,f in enumerate(p))]
            if not bad:
                break
            e = max(range(len(raw)),key=lambda k:(sum(p[k]!=k for p in bad),-sum(p[k]!=k for p in stabilizer)))
            fixed.append(e)
            stabilizer = [p for p in stabilizer if p[e]==e]
        roots.append((first+j,cell,tuple(fixed),(),None,prior))
    return roots


def embedded_cover_domains(mask,raw,prior,key,index,sources,*,cost_cases=False,allow_above_cap=False):
    """Intersect the labeled low-energy covers of up to two overlapping fragments."""
    size,code = key
    require(key in sources and type(index) is int and 0<=index<len(sources[key]),"missing embedded distance cover")
    cap,leaves,_ = sources[key][index]
    occurrences = [edges for _,child,edges in induced(N,mask,(size,)) if child==code
                   and (allow_above_cap or fragment_ceiling(mask,code,edges)<cap)][:2]
    require(occurrences,"no eligible occurrence for the embedded cover")
    base_box = budget_support(raw,prior)
    if base_box is None:
        return []
    if not cost_cases and all(fragment_ceiling(mask,code,edges)>=cap for edges in occurrences):
        # The all-above-cap alternative already contributes this whole box.
        return [(0,base_box,(),(),None,prior)]
    families = []
    fragment_group = ColoredMoments(size,code).group()
    for edges in occurrences:
        ceiling = fragment_ceiling(mask,code,edges)
        bits = sum(((mask>>e)&1)<<j for j,e in enumerate(edges))
        mapping = canonical_edge_map(size,bits,code)
        canonical = tuple(edges[mapping.index(j)] for j in range(len(edges)))
        labelings = []
        for p in fragment_group:
            labels = tuple(canonical[e] for e in p)
            labelings.append((labels,tuple(labels.index(e) for e in edges)))
        cases = {}
        if ceiling>=cap:
            # The archived leaves cover the low-energy alternative only.
            # In its complement every fragment distance is free and the
            # fragment energy itself is at least cap. The zero table adds
            # no radial cost to that lower bound.
            domain = tuple(base_box[e] for e in edges)
            zero_table = tuple((a,b if b>a else a+F(1,4096),(0,)) for a,b in domain)
            cases[edges,domain,(),ceiling-cap,zero_table] = None
        for domain,order,floor,table in leaves:
            slack = ceiling-F(floor,BUDGET_UNIT)
            if slack<0:
                continue
            for labels,inverse in labelings:
                initial = tuple((max(l,base_box[e][0]),min(h,base_box[e][1])) for (l,h),e in zip(domain,labels,strict=True))
                if any(a>b for a,b in initial):
                    continue
                child = budget_support(loc._clip_order(initial,order),(slack,table))
                if child is not None:
                    # Record in the original edge order. Symmetries fixing
                    # a leaf's intervals, orders and radial costs then give
                    # exactly the same labeled case before the Cartesian product.
                    case = (edges,tuple(child[k] for k in inverse),tuple(sorted((labels[e],labels[f]) for e,f in order)),
                            slack,tuple(table[k] for k in inverse))
                    cases[case] = None
        families.append(tuple(cases))
    group = ColoredMoments(N,mask).group()
    actions = [(p,tuple(p.index(e) for e in range(len(raw)))) for p in group]
    common = ([(i,occurrences[1].index(e)) for i,e in enumerate(occurrences[0]) if e in occurrences[1]]
              if len(occurrences)==2 else [])
    unique = set()
    labeled = []
    for placements in product(*families):
        if common and any(placements[0][1][i][1]<placements[1][1][j][0] or placements[1][1][j][1]<placements[0][1][i][0]
                          for i,j in common):
            continue
        box = list(base_box)
        order = tuple(sorted({pair for _,_,comparisons,_,_ in placements for pair in comparisons}))
        for labels,child,_,_,_ in placements:
            for e,(a,b) in zip(labels,child,strict=True):
                l,h = box[e]
                box[e] = max(l,a),min(h,b)
        if any(a>b for a,b in box):
            continue
        box = loc._clip_order(tuple(box),order)
        if box is not None:
            for labels,_,_,slack,table in placements:
                child = budget_support(tuple(box[e] for e in labels),(slack,table))
                if child is None:
                    box = None
                    break
                narrowed = list(box)
                for e,q in zip(labels,child,strict=True):
                    narrowed[e] = q
                box = loc._clip_order(tuple(narrowed),order)
                if box is None:
                    break
        box = budget_support(box,prior)
        if box is not None:
            if cost_cases:
                labeled.append((box,order,tuple((edges,fragment_ceiling(mask,code,edges)-slack,table)
                                                for edges,_,_,slack,table in placements)))
                continue
            # A root keeps just the distance intervals and the order. Thus
            # identical relabeled roots from distinct placements can be merged.
            canonical = min((tuple(box[e] for e in inverse),tuple(sorted((p[e],p[f]) for e,f in order))) for p,inverse in actions)
            unique.add(canonical)
    if cost_cases:
        return labeled
    roots = []
    first = (1<<(len(unique)-1).bit_length())-1
    for j,(box,order) in enumerate(sorted(unique)):
        # The closed fragment cells can touch at one value. Widen only
        # degenerate axes before constructing normalized moment coordinates.
        box = tuple((a,b) if a<b else (max(l,a-F(1,4096)),min(h,b+F(1,4096)))
                    for (a,b),(l,h) in zip(box,raw,strict=True))
        comparisons = set(order)
        fixed,actions = [],group
        while True:
            bad = [p for p in actions if any(box[e]!=box[f] for e,f in enumerate(p)) or {(p[e],p[f]) for e,f in order}!=comparisons]
            if not bad:
                break
            e = max(range(len(raw)),key=lambda f:(sum(p[f]!=f for p in bad),-sum(p[f]!=f for p in actions)))
            fixed.append(e)
            actions = [p for p in actions if p[e]==e]
        roots.append((first+j,box,tuple(fixed),order,None,prior))
    return roots


def paired_fragment_images(mask,raw,prior,selection,sources):
    size,code,index = selection
    roots = embedded_cover_domains(mask,raw,prior,(size,code),index,sources,allow_above_cap=True)
    group = ColoredMoments(N,mask).group()
    images = set()
    for _,box,_,order,_,_ in roots:
        for p in group:
            images.add((tuple(box[p.index(e)] for e in range(len(raw))),tuple(sorted((p[e],p[f]) for e,f in order))))
    return tuple(sorted(images))


def paired_fragment_projection(graph,box,images):
    """Enclose a labeled cell in the union of the compatible joint fragment placements."""
    hull,common = None,None
    incoming = set(graph.order)
    for sub,comparisons in images:
        if any(b<l or h<a for (a,b),(l,h) in zip(box,sub,strict=True)):
            continue
        clipped = tuple((max(a,l),min(b,h)) for (a,b),(l,h) in zip(box,sub,strict=True))
        clipped = loc._clip_order(clipped,(*graph.order,*comparisons))
        if clipped is None:
            continue
        hull = clipped if hull is None else tuple((min(l,a),max(h,b)) for (l,h),(a,b) in zip(hull,clipped,strict=True))
        extra = set(comparisons)-incoming
        common = extra if common is None else common.intersection(extra)
        if hull==box and not common:
            return box,graph.order
    if hull is None:
        return None,graph.order
    group = graph.group()
    forced = {(e,f) for e,f in common if all((p[e],p[f]) in common for p in group)}
    order = tuple(sorted(incoming|forced)) if forced else graph.order
    # Intersect all images of the derived coordinate bound within the
    # receiving stabilizer, which preserves the case and both sets of orders.
    narrowed = list(hull)
    for orbit in graph.edge_orbits():
        low,high = max(hull[e][0] for e in orbit),min(hull[e][1] for e in orbit)
        if low>high:
            return None,order
        for e in orbit:
            narrowed[e] = low,high
    return loc._clip_order(tuple(narrowed),order),order


@lru_cache(maxsize=8192)
def paired_bin_minimum(row,a,b):
    return budget_minimum(row,a,b)


def paired_fragment_energy_rows(graph,box,cases,ceilings=None):
    """Bound fragment energies on every compatible labeled placement."""
    if not cases:
        return None,None
    subsets = tuple(piece[0] for piece in cases[0][2])
    require(len(subsets) in (1,2),"invalid number of embedded fragments")
    weights = ((1,),) if len(subsets)==1 else ((1,0),(0,1),(1,1),(1,2),(2,1))
    minima = [None]*len(weights)
    hull = None
    for domain,order,pieces in cases:
        if any(a>h or b<l for (a,b),(l,h) in zip(box,domain,strict=True)):
            continue
        clipped = tuple((max(a,l),min(b,h)) for (a,b),(l,h) in zip(box,domain,strict=True))
        clipped = loc._clip_order(clipped,(*graph.order,*order))
        if ceilings is not None and clipped is not None:
            # Each occurrence has an energy ceiling U minus a certified
            # exterior floor. Apply these budgets to the same labeled q.
            clipped = budget_support(clipped,graph.prior_budget)
            for edges,floor,table in pieces:
                if clipped is None:
                    break
                local = budget_support(tuple(clipped[e] for e in edges),(ceilings[edges]-floor,table))
                if local is None:
                    clipped = None
                    break
                updated = list(clipped)
                for e,interval in zip(edges,local,strict=True):
                    updated[e] = interval
                clipped = loc._clip_order(tuple(updated),(*graph.order,*order))
            if clipped is not None:
                hull = clipped if hull is None else tuple((min(a,l),max(b,h)) for (a,b),(l,h) in zip(hull,clipped,strict=True))
        if clipped is None:
            continue
        floors = []
        for edges,floor,table in pieces:
            cost = sum(paired_bin_minimum(row,*clipped[e]) for e,row in zip(edges,table,strict=True))
            value = floor+F(cost,BUDGET_UNIT)
            known = graph.local_fragment_floors.get(edges)
            floors.append(max(known,value) if known is not None else value)
        for i,coefficients in enumerate(weights):
            lower = sum(c*v for c,v in zip(coefficients,floors,strict=True))
            minima[i] = lower if minima[i] is None else min(minima[i],lower)
    if minima[0] is None:
        return None,None
    rows = []
    for coefficients,floor in zip(weights,minima,strict=True):
        terms = Counter()
        for edges,weight in zip(subsets,coefficients,strict=True):
            if weight:
                terms.update({e:weight for e in edges})
        rows.append((dict(terms),floor,"paired_fragment_energy"))
    if ceilings is None:
        return rows,box
    # Retain the union of all compatible placements, then impose bounds
    # valid for every relabeling in the receiving cell's stabilizer.
    tightened = list(hull)
    for orbit in graph.edge_orbits():
        a,b = max(hull[e][0] for e in orbit),min(hull[e][1] for e in orbit)
        if a>b:
            return None,None
        for e in orbit:
            tightened[e] = a,b
    return rows,loc._clip_order(tuple(tightened),graph.order)


def apply_paired_energy(graph,inst,box,short_cut,key,cases,*,cell_budgets=False):
    ceilings = None
    initial = box
    if cell_budgets:
        outside = complement_fragment_floors(graph.mask,box,graph.fragment_bounds,{key:graph.maximum_covers.get(key,())},
                                            graph.local_fragment_floors,inst.n,packing=True)
        ceilings = {edges:inst.U-floor for edges,floor in outside.items()}
    rows,box = paired_fragment_energy_rows(graph,box,cases,ceilings)
    if box is None:
        return None,True
    old = [graph.local_fragment_floors.get(tuple(terms),graph.fragment_bounds[key]) for terms,_,_ in rows[:2]]
    require(all(v is not None for v in old),"paired costs lack their baseline fragment bounds")
    floors = [max(v,row[1]) for v,row in zip(old,rows[:2],strict=True)]
    mixed = []
    if len(floors)==2:
        mixed = [row for row,(a,b) in zip(rows[2:],((1,1),(1,2),(2,1)),strict=True) if row[1]>a*floors[0]+b*floors[1]]
    if not mixed and floors==old:
        return box,box!=initial
    graph.marked_rows = (*graph.marked_rows,*mixed)
    if floors!=old:
        for (terms,_,_),v in zip(rows[:2],floors,strict=True):
            graph.local_fragment_floors[tuple(terms)] = v
        box = fragment_exclusion_support(inst,graph.mask,box,graph.order,rank=True,prior=LOWER,short_cut=short_cut,
                                         radon=True,fragment_bounds=graph.fragment_bounds,occurrences=graph.local_fragment_floors)
        if box is not None:
            box = cap_fragment_support(inst,graph.mask,box,short_cut,graph.fixed,graph.marked_face)
    return box,True


def budget_tree_domains(mask,raw,tree,prior,proper_sources=None):
    if "embedded_cover" in tree:
        require(proper_sources and tree_mark(mask,tree) is None and not any(tree.get(k) for k in ("intersection_cover","star_shell",
                "outer_shell_cut","strong_maximum_cut","diameter_bins","ordered_axes","penalty_axes","mean_partition",
                "shell_partition","energy_partition","strong_six_maximum")),"unattached or overlapping embedded partition")
        size,code,index = tree["embedded_cover"]
        return embedded_cover_domains(mask,raw,prior,(size,code),index,proper_sources)
    if "strong_six_maximum" in tree:
        require(tree_mark(mask,tree) is None and not any(tree.get(k) for k in ("intersection_cover","star_shell",
                "outer_shell_cut","strong_maximum_cut","diameter_bins","ordered_axes","penalty_axes","mean_partition",
                "shell_partition","energy_partition")),"overlapping six-point maximum partitions")
        edges = tuple(tree["strong_six_maximum"])
        require(any(code==0 and keep==edges for _,code,keep in induced(N,mask,(6,))),
                "maximum partition needs a physical all-strong six-point subset")
        root = budget_support(raw,prior)
        if root is None:
            return []
        group = ColoredMoments(N,mask).group()
        keep = set(edges)
        actions = [p for p in group if {p[f] for f in edges}==keep]
        cells = []
        for e in edges:
            if e!=min(p[e] for p in actions):
                continue
            order = tuple((e,f) for f in edges if f!=e)
            box = loc._clip_order(root,order)
            if box is None:
                continue
            fixed = [e]
            stabilizer = [p for p in group if p[e]==e]
            while True:
                bad = [p for p in stabilizer if {p[f] for f in edges}!=keep or any(box[k]!=box[v] for k,v in enumerate(p))]
                if not bad:
                    break
                f = max(range(len(box)),key=lambda k:(sum(p[k]!=k for p in bad),-sum(p[k]!=k for p in stabilizer)))
                fixed.append(f)
                stabilizer = [p for p in stabilizer if p[f]==f]
            modes = (False,True) if "strong_six_energy" in tree else (None,)
            cells.extend((box,tuple(fixed),order,{"six_high":high} if high is not None else None,prior) for high in modes)
        first = (1<<(len(cells)-1).bit_length())-1
        return [(first+j,*cell) for j,cell in enumerate(cells)]
    if "energy_partition" in tree:
        require(tree_mark(mask,tree) is None and not any(tree.get(k) for k in ("intersection_cover","star_shell",
                "outer_shell_cut","strong_maximum_cut","diameter_bins","ordered_axes","penalty_axes","mean_partition",
                "shell_partition")),"fragment energy cells overlap another root partition")
        size,code,_ = tree["energy_partition"]
        clipped = budget_support(raw,prior)
        if clipped is None:
            return []
        cases = proper_energy_cases(N,mask,[(clipped,(),(),prior,None,None,True)],None,(size,code))
        start = (1<<(len(cases)-1).bit_length())-1
        return [(start+j,cell,fixed,order,{"fragment_energy":assignment},budget)
                for j,(cell,fixed,order,budget,_,_,_,assignment) in enumerate(cases)]
    if "star_shell" in tree:
        require(tree_mark(mask,tree) is None and not any(tree.get(k) for k in ("intersection_cover","outer_shell_cut",
                "strong_maximum_cut","diameter_bins","ordered_axes","penalty_axes","mean_partition","shell_partition")),
                "incident shell overlaps another root partition")
        vertex,cut = tree["star_shell"]
        return star_shell_domains(mask,raw,vertex,F(cut),prior)
    if "intersection_cover" in tree:
        require(tree_mark(mask,tree) is None and not any(tree.get(k) for k in ("outer_shell_cut","strong_maximum_cut",
                "diameter_bins","ordered_axes","penalty_axes","mean_partition","shell_partition")),
                "intersection cover cannot be combined with another root partition")
        cover = tree["intersection_cover"]["cells"]
        require(cover,"empty intersection forest")
        start = (1<<(len(cover)-1).bit_length())-1
        group = ColoredMoments(N,mask).group()
        cells = []
        for j,cell in enumerate(cover):
            encoded,edges,*profiles = cell
            require(len(profiles)==int(tree["intersection_cover"].get("energy_profiles") is True),
                    "combined frontier cell has different energy premises")
            box = tuple((F(a),F(b)) for a,b in encoded)
            order = tuple(map(tuple,edges))
            box = budget_support(box,prior)
            if box is not None:
                box = loc._clip_order(box,order)
            if box is None:
                continue
            if tree.get("padded_intersection_points") is True:
                # Two closed shell intervals can meet at one dyadic value.
                # Enlarge those point coordinates within the original colored
                # support so normalized moment variables have positive width.
                widened = []
                for (a,b),(lo,hi) in zip(box,raw,strict=True):
                    if a==b:
                        if a<hi:
                            b = min(hi,a+F(1,4096))
                        elif lo<a:
                            a = max(lo,b-F(1,4096))
                    widened.append((a,b))
                box = tuple(widened)
            comparisons = set(order)
            fixed = []
            stabilizer = group
            while True:
                bad = [p for p in stabilizer if any(box[e]!=box[f] for e,f in enumerate(p)) or
                       {(p[e],p[f]) for e,f in order}!=comparisons or profiles and
                       any(encoded[e]!=encoded[f] or rows[e]!=rows[f] for _,rows in profiles[0] for e,f in enumerate(p))]
                if not bad:
                    break
                e = max(range(len(box)),key=lambda e:(sum(p[e]!=e for p in bad),-sum(p[e]!=e for p in stabilizer)))
                fixed.append(e)
                stabilizer = [p for p in stabilizer if p[e]==e]
            cells.append((start+j,box,tuple(fixed),order,None,prior))
        return cells
    if "outer_shell_cut" in tree:
        require(tree_mark(mask,tree) is None and not any(tree.get(k) for k in
                ("diameter_bins","ordered_axes","penalty_axes","mean_partition","shell_partition","strong_maximum_cut")),
                "incompatible physical shell census")
        return physical_shell_domains(mask,raw,F(tree["outer_shell_cut"]),prior)
    if "strong_maximum_cut" in tree:
        require(tree_mark(mask,tree) is None and not any(tree.get(k) for k in
                ("diameter_bins","ordered_axes","penalty_axes","mean_partition","shell_partition")),
                "incompatible maximum strong-edge cover")
        cut = F(tree["strong_maximum_cut"])
        clipped = budget_support(raw,prior)
        if clipped is None:
            return [(0,raw,(),(),None,prior)]
        strong = [e for e in range(len(raw)) if not (mask>>e&1)]
        require(strong,"maximum cover needs a strong edge")
        low = list(clipped)
        for f in strong:
            low[f] = low[f][0],min(low[f][1],cut)
        cells = [(tuple(low),(),(),None,prior)] if all(a<=b for a,b in low) else []
        for orbit in ColoredMoments(N,mask).edge_orbits():
            e = orbit[0]
            if e not in strong:
                continue
            high = list(clipped)
            for f in strong:
                high[f] = high[f][0],min(high[f][1],clipped[e][1])
            high[e] = max(high[e][0],cut),high[e][1]
            if all(a<=b for a,b in high):
                order = tuple((e,f) for f in strong if f!=e)
                cells.append((tuple(high),(e,),order,None,prior))
        require(cells,"maximum strong-edge cover is empty")
        start = (1<<(len(cells)-1).bit_length())-1
        return [(start+j,*cell) for j,cell in enumerate(cells)]
    if "shell_partition" in tree:
        require(tree_mark(mask,tree) is None and not any(tree.get(k) for k in
                ("diameter_bins","ordered_axes","penalty_axes","mean_partition")),"incompatible shell partition")
        edges,cut = tree["shell_partition"]
        cut = F(cut)
        edge_type = int(tree.get("shell_kind","weak")=="weak")
        require(tree.get("shell_kind","weak") in ("strong","weak"),"invalid shell edge type")
        require(1<=len(edges)<=4 and edges==sorted(set(edges)) and
                all(type(e) is int and 0<=e<len(raw) and (mask>>e&1)==edge_type for e in edges),"invalid shell axes")
        actions = []
        for p in ColoredMoments(N,mask).group():
            require({p[e] for e in edges}==set(edges),"shell axes must be invariant under relabeling")
            actions.append([edges.index(p[e]) for e in edges])
        clipped = budget_support(raw,prior)
        if clipped is None:
            return [(0,raw,(),(),None,prior)]
        cells = []
        for bits in range(1<<len(edges)):
            if any(sum((bits>>j&1)<<k for j,k in enumerate(p))<bits for p in actions):
                continue
            high = tuple(e for j,e in enumerate(edges) if bits>>j&1)
            low = tuple(e for e in edges if e not in high)
            box = list(clipped)
            for e in high:
                box[e] = max(box[e][0],cut),box[e][1]
            for e in low:
                box[e] = box[e][0],min(box[e][1],cut)
            if all(a<=b for a,b in box):
                # Fixing either side pointwise preserves both distance bins.
                cells.append((tuple(box),min((high,low),key=len),(),None,prior))
        require(cells,"empty weak shell covering partition")
        start = (1<<(len(cells)-1).bit_length())-1
        return [(start+j,*cell) for j,cell in enumerate(cells)]
    if "mean_partition" in tree:
        require(tree_mark(mask,tree) is None and not any(tree.get(k) for k in ("diameter_bins","ordered_axes","penalty_axes")),
                "incompatible orbit mean covering cells")
        e,count = tree["mean_partition"]
        require(type(count) is int and 2<=count<=16 and type(e) is int and 0<=e<len(raw),"invalid orbit mean partition")
        orbit = next(o for o in ColoredMoments(N,mask).edge_orbits() if e in o)
        clipped = budget_support(raw,prior)
        if clipped is None:
            return [(0,raw,(),(),None,prior)]
        lo,hi = clipped[e]
        require(all(clipped[f]==(lo,hi) for f in orbit),"noninvariant orbit mean root intervals")
        limits = [lo+(hi-lo)*F(i,count)**2 for i in range(count+1)]
        first = (1<<(count-1).bit_length())-1
        cells = []
        for j,(a,b) in enumerate(zip(limits,limits[1:])):
            box = list(clipped)
            interval = max(lo,len(orbit)*a-(len(orbit)-1)*hi),min(hi,len(orbit)*b-(len(orbit)-1)*lo)
            for f in orbit:
                box[f] = interval
            cells.append((first+j,tuple(box),(),(),(tuple(orbit),a,b),prior))
        return cells
    if "penalty_axes" not in tree:
        return [(*entry,prior) for entry in moment_tree_domains(mask,raw,tree)]
    require(prior is not None and tree_mark(mask,tree) is None and not tree.get("diameter_bins")
            and not tree.get("ordered_axes"),"invalid marginal penalty partition")
    axes = tree["penalty_axes"]
    orbits = {o[0]:o for o in ColoredMoments(N,mask).edge_orbits()}
    require(axes and all(type(e) is int and e in orbits for e in axes) and len(set(axes))==len(axes),
            "invalid penalty orbit representatives")
    slack,table = prior
    divisor = tree.get("penalty_divisor",3)
    require(type(divisor) is int and divisor>0,"invalid radial penalty threshold")
    threshold = (slack*BUDGET_UNIT/divisor).__floor__()
    impossible = (slack*BUDGET_UNIT).__floor__()+1
    low_table = list(table)
    cases = []
    for e in axes:
        a,b,values = table[e]
        require(all(table[f]==table[e] for f in orbits[e]),"noninvariant penalty orbit")
        low = a,b,tuple(v if v<=threshold else impossible for v in values)
        for f in orbits[e]:
            low_table[f] = low
        regions = []
        for j,v in enumerate(values):
            if v<=threshold:
                continue
            if regions and regions[-1][1]==j:
                regions[-1][1] = j+1
            else:
                regions.append([j,j+1])
        for left,right in regions:
            reserved = min(values[left:right])
            remaining = slack-F(reserved,BUDGET_UNIT)
            if remaining<0:
                continue
            box = list(raw)
            l,h = max(raw[e][0],a+(b-a)*F(left,len(values))),min(raw[e][1],a+(b-a)*F(right,len(values)))
            if l>h:
                continue
            box[e] = l,h
            local = list(table)
            local[e] = a,b,tuple(v-reserved if left<=j<right else impossible for j,v in enumerate(values))
            cases.append((tuple(box),(e,),(),None,(remaining,tuple(local))))
    # Choose a containing radial cell for every distance. Either all marked
    # orbits have low penalty or one high member relabels to its representative.
    # Both adjacent cells give valid lower bounds at a shared grid boundary.
    cases.insert(0,(raw,(),(),None,(slack,tuple(low_table))))
    first = (1<<(len(cases)-1).bit_length())-1
    return [(first+i,*entry) for i,entry in enumerate(cases)]


def case_mark(mark,sign,tree):
    if mark is None or tree.get("height_partition") is not True:
        return mark
    face,guests = mark
    return (face,tuple(v for i,v in enumerate(guests) if not sign>>i&1),
            tuple(v for i,v in enumerate(guests) if sign>>i&1))


def set_tree_mark(graph,mark,sign,values):
    if mark is None and isinstance(sign,tuple):
        graph.mean_cell = sign
    if mark is not None:
        graph.marked_face = mark
        if len(mark)==3:
            face,positive,negative = mark
            common = face_guests(graph.mask,face,graph.n)
            guests = tuple(v for v in sorted((*positive,*negative)) if v in common)
            bits = sum(1<<j for j,v in enumerate(guests) if v in negative)
        else:
            face,guests = mark
            graph.face_sign = sign
            bits = int(sign<0)
        graph.marked_rows = tuple(face_fragment_rows(graph.mask,face,guests,bits,values,graph.n))


def marked_budget_sweep(inst,short_cut,pending):
    sources = {}
    for path in CHECKPOINTS.glob("face5_*.json.gz"):
        r = read_json(path)
        key = r["weak"],r["sign"],r["mode"]
        if key not in sources or F(r["lower"])>F(sources[key]["lower"]):
            sources[key] = r
    records = {key:F(r["lower"]) for key,r in sources.items()}
    for mask in pending:
        if stopping():
            return
        root = best_moment_root(mask)
        if root is None:
            continue
        slack,table = root_marginal_budget(inst,mask,short_cut,root,construction=True)
        hulls = cost_energy_hulls(mask,table)
        bounds,refs = tree_fragment_bounds(mask)
        faces = sorted(combinations(range(N),3),key=lambda f:-len(face_guests(mask,f)))
        best = None
        for face in [(),*(f for f in faces[:6] if len(face_guests(mask,f))>=2)]:
            cases = []
            count = 1<<(len(face_guests(mask,face))-1) if face else 1
            for bits in range(count):
                constraints = marked_case_rows(mask,face,bits,bounds,records)
                dual = propose_marked_budget(inst,constraints,hulls)
                if dual is None:
                    break
                floor = marked_budget_dual(inst,constraints,hulls,*dual)
                if floor<=slack:
                    best = floor if best is None else max(best,floor)
                    break
                cases.append([*dual,str(floor)])
            if len(cases)==count:
                publish_exclusion_json(mask,"marked_budget",dict(mask=mask,root_budget=root,fragment_support=refs,
                    face=list(face),fragments=list(sources.values()) if face else [],cases=cases))
                print(f"marked budget excluded {mask} cases={count}",flush=True)
                break
        else:
            print(f"marked budget {mask} open residual={float(slack-best) if best is not None else None}",flush=True)


def face_packing(inst,short_cut,pending):
    import numpy as np
    from scipy.optimize import OptimizeWarning,linprog
    rows = [read_json(p) for p in CHECKPOINTS.glob("face5_*.json.gz")]
    records = {}
    for r in rows:
        key = r["weak"],r["sign"],r["mode"]
        records[key] = max(records.get(key,F(r["lower"])),F(r["lower"]))
    bounds = dict(table_bounds())
    for key,r in available_fragment_moments().items():
        if bounds[key] is not None:
            bounds[key] = max(bounds[key],F(r["lower"]))
    for mask in pending:
        if stopping():
            return
        base_rows = [(dict.fromkeys(edges,F(1)),floor,None) for edges,floor in fragment_floor_rows(mask,bounds)]
        edge_bounds = [(-float(TAU),0) if mask>>e&1 else (-1,-float(TAU)) for e in range(comb(N,2))]
        faces = sorted(combinations(range(N),3),key=lambda face:-len(face_guests(mask,face)))
        best = -float("inf")
        for face in faces[:4]:
            guests = face_guests(mask,face)
            if len(guests)<2:
                continue
            cases = []
            for bits in range(1<<(len(guests)-1)):
                constraints = [*base_rows,*face_fragment_rows(mask,face,guests,bits,records)]
                matrix = np.zeros((len(constraints),comb(N,2)))
                for i,(row,_,_) in enumerate(constraints):
                    for e,weight in row.items():
                        matrix[i,e] = -float(weight)
                with catch_warnings():
                    filterwarnings("ignore",message="Unrecognized options detected",category=OptimizeWarning)
                    lp = linprog(np.ones(comb(N,2)),A_ub=matrix,b_ub=[-float(v) for _,v,_ in constraints],
                                 bounds=edge_bounds,options={"threads":1})
                if not lp.success:
                    break
                cases.append(float(lp.fun))
            if len(cases)==1<<(len(guests)-1):
                best = max(best,min(cases))
        print(f"marked five packing mask={mask} proposal_floor={best:.9f}",flush=True)


def available_fragment_moments():
    records = {}
    for path in sorted(CHECKPOINTS.glob("moment_[567]_*.json.gz")):
        row = read_json(path)
        key = row["size"], row["mask"]
        if key not in records or F(row["lower"]) > F(records[key]["lower"]):
            records[key] = row
    return records


def fragment_packing(mask, bounds):
    import numpy as np
    from scipy.optimize import linprog, OptimizeWarning

    rows = list(fragment_floor_rows(mask, bounds))
    incidences = np.zeros((len(rows), comb(N, 2)))
    for i, (edges, _) in enumerate(rows):
        incidences[i, list(edges)] = -1
    intervals = [(-float(TAU), 0) if mask >> e & 1 else (-1, -float(TAU))
                 for e in range(comb(N, 2))]
    with catch_warnings():
        filterwarnings("ignore", message="Unrecognized options detected", category=OptimizeWarning)
        result = linprog(np.ones(comb(N, 2)), A_ub=incidences,
                         b_ub=[-float(value) for _, value in rows], bounds=intervals,
                         options={"threads": 1})
    if not result.success:
        return [], -comb(N, 2)
    weights = [[i, w] for i, v in enumerate(result.ineqlin.marginals)
               if (w := round(-float(v) * (1 << 32))) > 0]
    return weights, combined_fragment_floor(mask, bounds, weights)


def fragment_moment_path(directory, size, code, revision=1):
    require(type(revision) is int and revision >= 1, "invalid moment fragment revision")
    suffix = "" if revision == 1 else f"_{revision}"
    return directory / f"moment_fragment_{size}_{code}{suffix}.json.gz"


@lru_cache(maxsize=128)
def fragment_profile(path, inst, size, code, short_cut,geometry=False):
    row = read_json(path)
    require(row["size"]==size and row["mask"]==code and size in SIZES and
            set(row)=={"size","mask","lower","dual"} and row["dual"]["degree"]==4,
            "profile needs an unconditional quartic fragment archive")
    fragment = replace(inst,n=size,is_stationary=False)
    graph = ColoredMoments(size,code)
    edges = {}
    support = symmetric_support(fragment,code,short_cut)
    constant = graph.colored_floor(fragment,support,row["dual"],separable=edges)
    if geometry:
        basic = retained_geometry(graph,fragment,support,row["dual"])
        if geometry in ("projected","radial_quartic"):
            projected = retained_geometry(graph,fragment,support,row["dual"],project=True)
            if geometry=="radial_quartic":
                return constant,edges,basic,projected,retained_geometry(graph,fragment,support,row["dual"],quartic=True)
            return constant,edges,basic,projected
        require(geometry is True,"unrecognized fragment geometry")
        return constant,edges,basic
    return constant,edges


def load_profiles(directory,refs,inst,short_cut,geometry=False):
    require(all(s in SIZES and type(c) is int and 0<=c<1<<comb(s,2)
                for s,c,*_ in refs),"invalid fragment profile references")
    return {(s,c):fragment_profile(fragment_moment_path(directory,s,c,*v),inst,s,c,short_cut,geometry)
            for s,c,*v in refs}


@lru_cache(maxsize=96)
def fragment_radial_costs(path,inst,size,code,short_cut):
    row = read_json(path)
    require(size in SIZES and row["size"]==size and row["mask"]==code and
            set(row)=={"size","mask","lower","dual"},"fragment radial costs require an unconditional proof")
    child = replace(inst,n=size,is_stationary=False)
    graph = ColoredMoments(size,code)
    costs = {}
    floor = graph.colored_floor(child,symmetric_support(child,code,short_cut),row["dual"],cell_costs=costs)
    require(floor==F(row["lower"]),"fragment radial base differs")
    table = tuple((a,b,tuple(max(0,(v*BUDGET_UNIT).__floor__()) for v in values))
                  for a,b,values in (costs[e] for e in range(graph.m)))
    return floor,table


def load_fragment_costs(directory,refs,inst,short_cut):
    return {(s,c):fragment_radial_costs(fragment_moment_path(directory,s,c,*v),inst,s,c,short_cut)
            for s,c,*v in refs}


def selected_maximum_covers(mask,size=N):
    refs = []
    for lower_size,code in {(s,c) for s,c,_ in induced(size,mask,range(5,size))}:
        for path in sorted(CHECKPOINTS.glob(f"moment_{lower_size}_{code}_max_cover*.json.gz")):
            rows = {(lower_size,code):read_json(path)}
            refs.extend(publish_fragment_references(rows,rows,maximum=True))
    return sorted(refs)


def maximum_cover_data(directory,refs):
    result = defaultdict(list)
    for size,code,*rev in refs:
        row = read_json(fragment_moment_path(directory,size,code,*rev))
        cover = row["cover"]
        require(size in SIZES and row["size"]==size and row["mask"]==code and cover.get("maximum") is True,
                "unrelated fragment maximum cover")
        orbit = next(o for o in ColoredMoments(size,code).edge_orbits() if o[0]==cover["edge"])
        result[size,code].append((orbit,tuple(map(F,cover["cuts"])),tuple(
            None if leaf["floor"] is None else F(leaf["floor"]) for leaf in cover["leaves"]),F(row["cap"])))
    return result


@lru_cache(maxsize=8192)
def upper_grid_energy(q):
    return POTENTIAL.energy_interval(Interval.rational(q)).bounds()[1]


def complement_fragment_floors(mask,box,bounds,covers,local=None,n=N,packing=False):
    """Subtract a certified upper bound on shared edges from a second fragment floor."""
    unit = BUDGET_UNIT
    lows = [(unit*radial_floor(Interval.rational(a,b),mask>>e&1)).__floor__() for e,(a,b) in enumerate(box)]
    widths = []
    for l,(a,b) in zip(lows,box,strict=True):
        # The Morse energy decreases and then increases, so the two outer
        # endpoints bound its maximum even for an interval crossing the well.
        left,right = F((a*4096).__floor__(),4096),F((b*4096).__ceil__(),4096)
        upper = max(upper_grid_energy(left),upper_grid_energy(right))
        widths.append((unit*upper).__ceil__()-l)
    total = sum(lows)
    rows = []
    targets = []
    for size,code,edges in induced(n,mask,range(5,n)):
        radial = sum(lows[e] for e in edges)
        if (size,code) in covers:
            targets.append((edges,radial))
        known = bounds.get((size,code)) if bounds is not None else None
        floor = max(LOWER[size],known if known is not None else LOWER[size])
        if local and edges in local:
            floor = max(floor,local[edges])
        if (size,code) in covers:
            bits = sum((mask>>e&1)<<i for i,e in enumerate(edges))
            labels = canonical_edge_map(size,bits,code)
            for orbit,cuts,values,cap in covers[size,code]:
                marked = [box[e] for i,e in zip(labels,edges,strict=True) if i in orbit]
                lo,hi = max(v[0] for v in marked),max(v[1] for v in marked)
                floor = max(floor,min([cap,*(v for a,b,v in zip(cuts[:-1],cuts[1:],values,strict=True)
                                              if v is not None and a<=hi and lo<=b)]))
        gain = (unit*floor).__floor__()-radial
        if gain>0:
            rows.append((set(edges),gain))
    result = {}
    for target,cost in targets:
        # E(outside S) >= L(T) - upper(T intersect S) + lower(outside S union T).
        net = [(source.difference(target),gain-sum(widths[e] for e in source.intersection(target))) for source,gain in rows]
        extra = max((gain for outside,gain in net),default=0)
        if packing and extra>0:
            useful = [(edges,gain) for edges,gain in net if gain>0]
            # Add several lower bounds at rational weights. Each exterior
            # edge has unit capacity; charge its full interval width for
            # any excess. Interior-edge charges are already in net.
            for chunk in (4,8):
                loads = [0]*len(box)
                benefit = 0
                for _ in range(16):
                    choices = [(chunk*gain-sum((max(0,loads[e]+chunk-8)-max(0,loads[e]-8))*widths[e] for e in edges),j)
                               for j,(edges,gain) in enumerate(useful)]
                    delta,j = max(choices)
                    if delta<=0:
                        break
                    benefit += delta
                    for e in useful[j][0]:
                        loads[e] += chunk
                extra = max(extra,benefit//8)
        result[target] = F(total-cost+max(0,extra),unit)
    return result


def maximum_fragment_support(inst,mask,box,covers,overlap_bounds=None,packing=False):
    require((inst.n==N and inst.is_stationary and inst.U==UPPER or 5<inst.n<N and not inst.is_stationary)
            and covers and all(s<inst.n for s,c in covers),"invalid fragment maximum contraction")
    constraints = []
    for size,code,edges in induced(inst.n,mask,range(5,inst.n)):
        if (size,code) not in covers:
            continue
        bits = sum(((mask>>e)&1)<<j for j,e in enumerate(edges))
        labels = canonical_edge_map(size,bits,code)
        for orbit,cuts,floors,cap in covers[size,code]:
            marked = tuple(e for k,e in zip(labels,edges,strict=True) if k in orbit)
            constraints.append((edges,marked,cuts,floors,cap))
    for _ in range(3):
        lower = [radial_floor(Interval.rational(a,b),mask>>e&1) for e,(a,b) in enumerate(box)]
        total = sum(lower)
        overlap = (complement_fragment_floors(mask,box,overlap_bounds,covers,n=inst.n,packing=packing) if overlap_bounds is not None else {})
        out = list(box)
        for edges,marked,cuts,floors,cap in constraints:
            exterior = total-sum(lower[e] for e in edges)
            ceiling = inst.U-max(exterior,overlap.get(edges,exterior))
            if ceiling>=cap:
                continue
            low,high = max(box[e][0] for e in marked),max(box[e][1] for e in marked)
            bins = [(max(a,low),min(b,high)) for a,b,v in zip(cuts[:-1],cuts[1:],floors,strict=True)
                    if v is not None and v<=ceiling and a<=high and low<=b]
            if not bins:
                return None
            for e in marked:
                a,b = box[e]
                b = min(b,bins[-1][1])
                # When all other edges are too short, this edge realizes the maximum.
                other = max((box[f][1] for f in marked if f!=e),default=F(-1))
                if other<bins[0][0] or other<box[e][0]:
                    feasible = [(l,h) for l,h in bins if l<=b and a<=h]
                    if not feasible:
                        return None
                    a,b = max(a,feasible[0][0]),min(b,feasible[-1][1])
                a,b = max(a,out[e][0]),min(b,out[e][1])
                if a>b:
                    return None
                out[e] = a,b
        if tuple(out)==box:
            break
        box = tuple(out)
    return box


def fragment_bin_sources(directory,refs,inst,short_cut):
    selected = {}
    for size,code,*rev in refs:
        if size!=5:
            continue
        path = fragment_moment_path(directory,size,code,*rev)
        row = read_json(path)
        if "fragment_support" in row or row["cover"].get("root_normalization") is not False:
            continue
        cap = F(row["cap"])
        if (size,code) not in selected or cap<selected[size,code][0]:
            selected[size,code] = (cap,path,inst,short_cut)
    return selected


@lru_cache(maxsize=32)
def fragment_bin_tables(path,inst,short_cut):
    row = read_json(path)
    n,code,cover = row["size"],row["mask"],row["cover"]
    require(n==5 and cover.get("maximum") is True and cover["root_normalization"] is False
            and "fragment_support" not in row,"invalid fragment bin source")
    cap = F(row["cap"])
    child = replace(inst,n=n,U=cap,is_stationary=False)
    root = cap_fragment_root_box(child,code,symmetric_support(child,code,short_cut),short_cut,None)
    generic = ColoredMoments(n,code)
    orbits = {o[0]:o for o in generic.edge_orbits()}
    model = cap_fragment_geometry(child,code,root,None)
    for e,sign,proof in row["coordinates"]:
        require(not proof["farkas"],"empty fragment root has no maximum cover")
        v = sdp.certificate_bound(model,proof,{model.variables["s"][e]:sign})
        root = cap_edge_bound(root,orbits[e],sign,v)
    axis = cover["edge"]
    orbit = orbits[axis]
    graph = ColoredMoments(n,code,fixed=(axis,))
    graph.order = tuple((axis,f) for f in orbit if f!=axis)
    actions = [(f,next(p for p in generic.group() if p[f]==axis)) for f in orbit]
    cuts = tuple(map(F,cover["cuts"]))
    bins = []
    for a,b,leaf in zip(cuts[:-1],cuts[1:],cover["leaves"],strict=True):
        if leaf["floor"] is None:
            continue
        box = fragment_cover_box(child,code,root,short_cut,axis,orbit,a,b,True)
        costs = {}
        floor = graph.colored_floor(child,box,leaf["dual"],cap_premise=True,cell_costs=costs)
        require(floor==F(leaf["floor"]),"fragment bin radial floor differs")
        data = []
        for e in range(graph.m):
            l,h,values = costs[e]
            require(len(values)%64==0,"unsupported fragment radial grid")
            block = len(values)//64
            data.append((l,h,tuple(max(0,(min(values[j:j+block])*BUDGET_UNIT).__floor__())
                                    for j in range(0,len(values),block))))
        bins.append((a,b,(floor*BUDGET_UNIT).__floor__(),tuple(data)))
    return orbit,actions,bins


def fragment_bin_floor(box,source):
    cap,path,inst,short_cut = source
    orbit,actions,bins = fragment_bin_tables(path,inst,short_cut)
    smallest = max(box[e][0] for e in orbit)
    largest = max(box[e][1] for e in orbit)
    best = cap
    for a,b,floor,tables in bins:
        if b<smallest or a>largest:
            continue
        for axis,action in actions:
            if box[axis][1]<max(a,smallest):
                continue
            gain = floor
            for e,(lo,hi) in enumerate(box):
                table = tables[action[e]]
                lo,hi = max(lo,table[0]),min(hi,table[1])
                if e in orbit:
                    hi = min(hi,b)
                if e==axis:
                    lo = max(lo,a,smallest)
                if lo>hi:
                    break
                gain += budget_minimum(table,lo,hi)
            else:
                best = min(best,F(gain,BUDGET_UNIT))
    return best


def local_fragment_support(graph,inst,box,short_cut,sources,covers=None,bin_sources=None):
    require(sources or covers,"cell fragment bounds need fragment sources")
    for size,code,edges in induced(inst.n,graph.mask,range(5,inst.n)):
        key = size,code
        baseline = graph.fragment_bounds[key]
        if baseline is None or key not in sources and (not covers or key not in covers):
            continue
        bits = sum(((graph.mask>>e)&1)<<j for j,e in enumerate(edges))
        permutation = canonical_edge_map(size,bits,code)
        local = baseline
        if key in sources:
            floor,table = sources[key]
            excess = sum(budget_minimum(table[k],*box[e]) for k,e in zip(permutation,edges,strict=True))
            local = max(local,F((floor*BUDGET_UNIT).__floor__()+excess,BUDGET_UNIT))
        if covers and key in covers:
            for orbit,cuts,floors,cap in covers[key]:
                intervals = [box[e] for k,e in zip(permutation,edges,strict=True) if k in orbit]
                low,high = max(q[0] for q in intervals),max(q[1] for q in intervals)
                # Below cap, the largest edge belongs to at least one overlapping bin.
                active = [v for v,a,b in zip(floors,cuts[:-1],cuts[1:],strict=True)
                          if v is not None and a<=high and low<=b]
                local = max(local,min([cap,*active]))
        if bin_sources and key in bin_sources:
            canonical = [None]*len(edges)
            for k,e in zip(permutation,edges,strict=True):
                canonical[k] = box[e]
            local = max(local,fragment_bin_floor(canonical,bin_sources[key]))
        if local>baseline:
            graph.local_fragment_floors[edges] = local
    if not graph.local_fragment_floors:
        return box
    restricted = fragment_exclusion_support(inst,graph.mask,box,graph.order,rank=True,prior=LOWER if inst.n==N else base.START_BOUNDS|LOWER,
        short_cut=short_cut,radon=True,fragment_bounds=graph.fragment_bounds,occurrences=graph.local_fragment_floors)
    return (None if restricted is None else
            cap_fragment_support(inst,graph.mask,restricted,short_cut,graph.fixed,graph.marked_face))


def selected_profiles(mask):
    records = {}
    for size,code in {(s,c) for s,c,_ in induced(N,mask,SIZES)}:
        path = CHECKPOINTS/f"moment_{size}_{code}.json.gz"
        if path.is_file():
            row = read_json(path)
            if (set(row)=={"size","mask","lower","dual"} and row["dual"]["degree"]==4
                    and not {"contact_counts","dilations"}.intersection(row["dual"])
                    and F(row["lower"])>-comb(size,2)):
                records[size,code] = row
    return publish_fragment_references(records,records,profiles=True)


def selected_proper_frontiers(mask,n=N,*,only=None):
    refs = []
    for size,code in sorted({(s,c) for s,c,_ in induced(n,mask,range(5,n))}):
        if only is not None and (size,code)!=only:
            continue
        for path in sorted(CHECKPOINTS.glob(f"moment_{size}_{code}_*proper*tree*.json.gz")):
            row = read_json(path)
            if "frontier_costs" in row and not row.get("minimizer_boundaries"):
                source = {(size,code):row}
                refs.extend(publish_fragment_references(source,source,proper=True))
    return refs


def proper_frontier_data(directory,refs):
    sources = defaultdict(list)
    for size,code,*rev in refs:
        row = read_json(fragment_moment_path(directory,size,code,*rev))
        require(row["size"]==size and row["mask"]==code and size in SIZES and
                "proper_tree" in row and not row.get("minimizer_boundaries"),"invalid embedded fragment frontier")
        leaves = []
        for _,encoded,order,(floor,values) in row["frontier_costs"]:
            box = tuple((F(l),F(h)) for l,h in encoded)
            table = tuple((a,b if b>a else a+F(1,4096),tuple(v)) for (a,b),v in zip(box,values,strict=True))
            leaves.append((box,tuple(map(tuple,order)),floor,table))
        leaves.sort(key=lambda leaf:leaf[2])
        sources[size,code].append((min(F(row["cap"]),F(row.get("target_floor",row["cap"]))),leaves,F(row["lower"])))
    return sources


def projection_frontier_data(directory,tree,proper_sources):
    ref = tree.get("projection_fragment_ref")
    if ref is None:
        return proper_sources
    require(isinstance(ref,list) and len(ref)==3 and all(type(v) is int for v in ref)
            and ref[0] in SIZES and ref[2]>0 and tree.get("paired_fragment_projection")==[*ref[:2],0],
            "unattached fragment projection source")
    return proper_frontier_data(directory,[ref])


def fragment_frontier_counts(sources):
    result = defaultdict(list)
    for (size,code),frontiers in sources.items():
        orbits = ColoredMoments(size,code).edge_orbits()
        labels = {tuple(o) for o in orbits}
        labels.update(tuple(e for e in range(comb(size,2)) if (code>>e&1)==t) for t in (0,1))
        for cap,leaves,lower in frontiers:
            for group in sorted(g for g in labels if g):
                for cut in (F(1),F(9,8),F(5,4),F(3,2),F(7,4),F(2),F(9,4),F(5,2)):
                    for above in (False,True):
                        by_count = {}
                        for box,_order,floor,_table in leaves:
                            hits = sum(box[e][0]>cut if above else box[e][1]<cut for e in group)
                            value = max(lower,F(floor,BUDGET_UNIT))
                            by_count[hits] = min(value,by_count.get(hits,value))
                        if any(by_count):
                            result[size,code].append((group,cut,above,cap,tuple(sorted(by_count.items()))))
    return result


def proper_frontier_support(graph,inst,box,short_cut,sources):
    improved = False
    for size,code,edges in induced(inst.n,graph.mask,{s for s,_ in sources}):
        if (size,code) not in sources:
            continue
        bits = sum(((graph.mask>>e)&1)<<j for j,e in enumerate(edges))
        mapping = canonical_edge_map(size,bits,code)
        canonical = [None]*len(edges)
        for e,k in zip(edges,mapping,strict=True):
            canonical[k] = box[e]
        # Each embedded configuration has at least one representative in the
        # fragment tree. The containing parent need not share its symmetries.
        old = graph.local_fragment_floors.get(edges,graph.fragment_bounds[size,code])
        if old is None or all(cap<=old for cap,_,_ in sources[size,code]):
            continue
        images = sorted({tuple(canonical[e] for e in p) for p in ColoredMoments(size,code).group()})
        floor = old
        for cap,leaves,_ in sources[size,code]:
            if cap<=floor:
                continue
            least = cap
            for case,order,base_floor,tables in leaves:
                if base_floor>=least*BUDGET_UNIT or least<=floor:
                    break
                for image in images:
                    if any(a>d or c>b for (a,b),(c,d) in zip(case,image,strict=True)):
                        continue
                    clipped = tuple((max(a,c),min(b,d)) for (a,b),(c,d) in zip(case,image,strict=True))
                    clipped = loc._clip_order(clipped,order)
                    if clipped is not None:
                        cost = sum(budget_minimum(t,a,b) for t,(a,b) in zip(tables,clipped,strict=True))
                        least = min(least,F(base_floor+cost,BUDGET_UNIT))
                        if least<=floor:
                            break
            floor = max(floor,least)
        if floor>old:
            graph.local_fragment_floors[edges] = floor
            improved = True
    if not improved:
        return box,False
    out = fragment_exclusion_support(inst,graph.mask,box,graph.order,rank=True,
                                     prior=LOWER if inst.n==N else base.START_BOUNDS|LOWER,short_cut=short_cut,
                                     radon=True,fragment_bounds=graph.fragment_bounds,occurrences=graph.local_fragment_floors)
    return (None if out is None else cap_fragment_support(inst,graph.mask,out,short_cut,graph.fixed,graph.marked_face)),True


def fragment_frontier_hull(box,actions,leaves,ceiling,parent_order=()):
    """Hull of the surviving labeled placements at a rigorously imposed fragment ceiling."""
    hull = [None]*len(box)
    comparisons = {tuple(p):tuple((p.index(e),p.index(f)) for e,f in parent_order) for p in actions} if parent_order else {}
    for domain,order,base_floor,table in leaves:
        slack = ceiling-F(base_floor,BUDGET_UNIT)
        if slack<0:
            # Leaves are sorted in increasing base floor.
            break
        for action in actions:
            trial = []
            for (l,h),j in zip(domain,action,strict=True):
                a,b = box[j]
                if a>h or l>b:
                    break
                trial.append((max(a,l),min(b,h)))
            else:
                clipped = loc._clip_order(tuple(trial),(*order,*comparisons.get(tuple(action),())))
                if clipped is not None:
                    clipped = budget_support(clipped,(slack,table))
                if clipped is not None:
                    for j,(a,b) in zip(action,clipped,strict=True):
                        hull[j] = (a,b) if hull[j] is None else (min(a,hull[j][0]),max(b,hull[j][1]))
                if tuple(hull)==box:
                    return box
    return tuple(hull) if hull[0] is not None else None


def proper_frontier_domains(graph,inst,box,short_cut,sources,*,ordered=False):
    if not sources:
        return box
    covers = {key:graph.maximum_covers.get(key,()) for key in sources}
    exterior = complement_fragment_floors(graph.mask,box,graph.fragment_bounds,covers,graph.local_fragment_floors,
                                          inst.n,packing=True)
    out = list(box)
    for size,code,edges in induced(inst.n,graph.mask,sorted({s for s,_ in sources})):
        if (size,code) not in sources:
            continue
        ceiling = inst.U-exterior[edges]
        active = [leaves for cap,leaves,_ in sources[size,code] if ceiling<cap]
        if not active:
            continue
        bits = sum(((graph.mask>>e)&1)<<j for j,e in enumerate(edges))
        mapping = canonical_edge_map(size,bits,code)
        inner = dict(zip(edges,mapping,strict=True))
        comparisons = tuple((inner[e],inner[f]) for e,f in graph.order if e in inner and f in inner) if ordered else ()
        canonical = [None]*len(edges)
        for e,k in zip(edges,mapping,strict=True):
            canonical[k] = out[e]
        domain = tuple(canonical)
        actions = ColoredMoments(size,code).group()
        for leaves in active:
            domain = fragment_frontier_hull(domain,actions,leaves,ceiling,comparisons)
            if domain is None:
                return None
        for e,k in zip(edges,mapping,strict=True):
            out[e] = domain[k]
    if tuple(out)==box:
        return box
    out = loc._clip_order(tuple(out),graph.order)
    return None if out is None else cap_fragment_support(inst,graph.mask,out,short_cut,graph.fixed,graph.marked_face)


def publish_fragment_references(used,moments,*,profiles=False,maximum=False,proper=False):
    references = []
    with archive_lock(ARCHIVES):
        for size, code in sorted(used):
            row = moments[size, code]
            revision = 1
            while True:
                path = fragment_moment_path(ARCHIVES, size, code, revision)
                if not path.exists():
                    write_json(path, row)
                    break
                existing = read_json(path)
                if existing["lower"]==row["lower"] and (not proper or existing==row) and (not maximum or existing.get("cover")==row.get("cover")
                        and existing.get("nested_maxima",[])==row.get("nested_maxima",[])) and (not profiles or
                    set(existing)=={"size","mask","lower","dual"} and existing["dual"]["degree"]==4
                    and not {"contact_counts","dilations"}.intersection(existing["dual"])):
                    break
                revision += 1
            references.append([size, code, revision])
    return references


def pack_fragments(pending):
    bounds = dict(table_bounds())
    moments = available_fragment_moments()
    for key, row in moments.items():
        if bounds[key] is not None:
            bounds[key] = max(bounds[key], F(row["lower"]))
    for mask in pending:
        weights, lower = fragment_packing(mask, bounds)
        if lower <= UPPER:
            continue
        used = set()
        listed = [(size,code) for size,code,_ in induced(N,mask,SIZES) if bounds[size,code] is not None]
        for i, _ in weights:
            key = listed[i]
            if key in moments and bounds[key] > table_bounds()[key]:
                used.add(key)
        references = publish_fragment_references(used,moments)
        publish_exclusion_json(mask,"fragment_dual",{
            "fragments": references, "weights": weights, "lower": str(lower)})
        print(f"fragment packing mask={mask} lower={base.round_down(lower)}", flush=True)


def symmetric_support(inst, mask, short_cut):
    # The stationary parent separation also bounds distances in its induced fragments.
    box = sdp.initial_box(inst, mask)
    return tuple((max(a,short_cut**2), b) for a,b in box)


def parent_moment_support(inst,mask,short_cut,bounds):
    raw = symmetric_support(inst,mask,short_cut)
    box = fragment_exclusion_support(inst,mask,raw,(),rank=True,prior=LOWER,
                                     short_cut=short_cut,radon=True,fragment_bounds=bounds)
    if box is None:
        return None
    return cap_fragment_support(inst,mask,box,short_cut)


def stationary_extent_model(inst,mask,box,short_cut,bounds,fixed=(),order=(),marked_face=None):
    face_rows = []
    restricted = trilateration_support(inst,mask,box,order,True,True,face_rows)
    if restricted is None:
        return None
    restricted = cap_fragment_support(inst,mask,restricted,short_cut,fixed,marked_face)
    if restricted is None:
        return None
    intrinsic = order
    if order and fixed:
        try:
            sdp.check_order(inst.n,mask,order)
        except ValueError:
            # A cell may first pin an edge or a marked face, then order a
            # smaller orbit. Its covering proof supplies those comparisons.
            intrinsic = ()
    model = curved_exclusion_model(inst,mask,restricted,intrinsic,(),LOWER,integrated_pairs=True,fragment_bounds=bounds)
    if order and not intrinsic:
        q = model.variables["s"]
        rows = tuple(base.ExactRow({q[j]:1,q[i]:-1},F(0),"conditional_distance_order") for i,j in order)
        model = replace(model,inequalities=(*model.inequalities,*rows))
    model = simplex_frame_cones(add_face_rows(with_force_residuals(model),face_rows))
    cutoff = base.ExactRow(sdp.energy_objective(model),inst.U,"sublevel_energy")
    return replace(model,inequalities=(*model.inequalities,cutoff),
                   psd_cones=(*model.psd_cones,area_cone(model.variables["W"])))


@lru_cache(maxsize=1)
def survey_frame_references():
    record = next(r for r in json.loads(SURVEY.read_text())["morse_3d"] if r["n"]==N and r["rho"]==RHO)
    refs = {}
    for row in record["all_local_minima"]:
        points = [[str(F(round(F(x)*4096),4096)) for x in p] for p in row["coordinates_extended_precision"]]
        pts,mask = base.canonical_witness(points,POTENTIAL,TAU)
        refs.setdefault(mask,pts)
    return refs


@lru_cache(maxsize=4)
def frame_labelings(size=N):
    import numpy as np
    pairs = np.asarray(census.edges(size))
    labels = np.asarray(list(permutations(range(size))),dtype=np.int8)
    index = np.zeros((size,size),dtype=np.int8)
    index[pairs[:,0],pairs[:,1]] = index[pairs[:,1],pairs[:,0]] = np.arange(len(pairs))
    return labels,index[labels[:,pairs[:,0]],labels[:,pairs[:,1]]]


def fragment_primal(inst,mask,short_cut):
    """Find an exactly checked Cartesian upper bound for a labeled distance graph."""
    import numpy as np
    from scipy.optimize import minimize
    n = inst.n
    raw = symmetric_support(inst,mask,short_cut)
    pairs = np.asarray(census.edges(n))
    left,right = pairs.T
    lo,hi = np.asarray(raw,dtype=float).T.copy()
    weak = np.array([bool(mask>>i&1) for i in range(len(pairs))])
    gap = np.sqrt(1-float(TAU))
    lo[~weak] = np.maximum(lo[~weak],(1-np.log(1+gap)/float(RHO))**2)
    cross = (1-np.log(1-gap)/float(RHO))**2
    lo[weak],hi[~weak] = np.maximum(lo[weak],cross),np.minimum(hi[~weak],cross)
    lo,hi = lo+2.**-18,hi-2.**-18
    labels,images = frame_labelings(n)
    survey = json.loads(SURVEY.read_text())["morse_3d"]
    starts = {}
    for series in survey:
        if series["rho"]!=RHO or series["n"] not in (n,N):
            continue
        for record in series["all_local_minima"]:
            points = np.array([[float(F(v)) for v in p] for p in record["coordinates_extended_precision"]])
            for subset in combinations(range(len(points)),n):
                xyz = points[list(subset)]
                q = ((xyz[left]-xyz[right])**2).sum(axis=1)[images]
                err = np.maximum(lo-q,0)+np.maximum(q-hi,0)
                score = np.einsum("ij,ij->i",err,err)
                j = int(score.argmin())
                signature = tuple(np.round(np.sort(q[j]),3))
                if signature not in starts or score[j]<starts[signature][0]:
                    starts[signature] = (float(score[j]),xyz[labels[j]])
    axes = np.arange(len(pairs))
    def distances(x):
        p = x.reshape(n,D)
        delta = p[left]-p[right]
        q = np.einsum("ij,ij->i",delta,delta)
        jac = np.zeros((len(pairs),n,D))
        jac[axes,left],jac[axes,right] = 2*delta,-2*delta
        return q,jac.reshape(len(pairs),n*D)
    def energy(x):
        q,jac = distances(x)
        r = np.sqrt(np.maximum(q,1.e-12))
        u = np.exp(float(RHO)*(1-r))
        return (u*(u-2)).sum(),(float(RHO)*u*(1-u)/r)@jac
    def constraints(x):
        q,_ = distances(x)
        return np.r_[q-lo,hi-q]
    def derivatives(x):
        _,j = distances(x)
        return np.vstack((j,-j))
    best = None
    for _,pts in sorted(starts.values(),key=lambda item:item[0])[:20]:
        x = (pts-pts.mean(axis=0)).ravel()
        proposal = minimize(energy,x,jac=True,method="SLSQP",constraints=[{"type":"ineq","fun":constraints,"jac":derivatives}],
                            options={"maxiter":260,"ftol":1.e-11})
        if np.min(constraints(proposal.x))< -1.e-6:
            continue
        p = tuple(tuple(F(round(v*(1<<32)),1<<32) for v in row) for row in proposal.x.reshape(n,D))
        q = loc._exact_q(p)
        if any(not a<=z<=b for z,(a,b) in zip(q,raw,strict=True)):
            continue
        values = [POTENTIAL.energy_interval(Interval.rational(z)).bounds() for z in q]
        if any((a<=-TAU if weak[e] else b>=-TAU) for e,(a,b) in enumerate(values)):
            continue
        upper = sum(b for a,b in values)
        if best is None or upper<best[0]:
            best = upper,p
    if best is None:
        print(f"fragment primal {n} mask={mask} found no certified placement",flush=True)
        return
    upper,p = best
    path = CHECKPOINTS/f"fragment_primal_{n}_{mask}.json.gz"
    if not path.is_file() or upper<F(read_json(path)["upper"]):
        write_json(path,dict(size=n,mask=mask,upper=str(upper),points=[[str(v) for v in row] for row in p]))
    print(f"fragment primal {n} mask={mask} exact_upper={float(upper):.10f} target={float(inst.U):.10f} below_target={upper<=inst.U}",flush=True)


def fit_stationary_frame(mask,box):
    """Choose physical Cartesian reference coordinates for the present labeled cell."""
    import numpy as np
    from scipy.optimize import minimize
    labels,edges = frame_labelings()
    pairs = np.asarray(census.edges(N))
    left,right = pairs.T
    lo,hi = np.asarray(box,dtype=float).T
    starts = []
    references = list(survey_frame_references().values())
    physical = CHECKPOINTS/f"fragment_primal_{N}_{mask}.json.gz"
    if physical.is_file():
        witness = read_json(physical)
        require(witness["size"]==N and witness["mask"]==mask,"unrelated stored Cartesian frame")
        references.append(witness["points"])
    for ref in references:
        pts = np.array([[float(F(v)) for v in point] for point in ref])
        squared = ((pts[left]-pts[right])**2).sum(axis=1)[edges]
        violations = np.maximum(lo-squared,0)+np.maximum(squared-hi,0)
        score = np.einsum("ij,ij->i",violations,violations)
        k = score.argmin()
        starts.append((float(score[k]),pts[labels[k]]))
    def objective(x):
        v = x.reshape(N,D)
        d = v[left]-v[right]
        q = np.einsum("ij,ij->i",d,d)
        r = np.sqrt(np.maximum(q,1.e-12))
        u = np.exp(float(RHO)*(1-r))
        penalty = q-np.clip(q,lo,hi)
        value = np.sum(u*(u-2))+250*(penalty@penalty)
        dg = 2*(float(RHO)*u*(1-u)/r+500*penalty)[:,None]*d
        grad = np.zeros_like(v)
        np.add.at(grad,left,dg)
        np.add.at(grad,right,-dg)
        return value,grad.ravel()
    best = None
    for _,pts in sorted(starts,key=lambda x:x[0])[:3]:
        fit = minimize(objective,pts.ravel(),method="L-BFGS-B",jac=True,options={"maxiter":120})
        if np.isfinite(fit.fun) and (best is None or fit.fun<best.fun):
            best = fit
    if best is not None:
        pts = best.x.reshape(N,D)
        pts = pts-pts.mean(axis=0)
        _,singular,axes = np.linalg.svd(pts,full_matrices=False)
        if min(singular)>.02 and min(np.linalg.norm(pts[left]-pts[right],axis=1))>.1:
            return [[str(F(round(4096*v),4096)) for v in row] for row in pts@axes.T]
    return survey_frame_references().get(mask) or read_json(SETUP)["witness"]


def stationary_frame(model,points,cuts):
    from run_morse7_rho3 import frame_rank_model
    require(len(points)==model.instance.n and all(len(p)==3 for p in points),"invalid stationary frame")
    reference = tuple(tuple(map(F,p)) for p in points)
    model = frame_rank_model(model,reference)
    model = base.with_pair_moment_rows(model,cuts)
    curved = sdp.curved_force_rows(model,loc._exact_q(reference))
    return replace(model,inequalities=(*model.inequalities,*curved))


def stationary_extent_box(graph,inst,box,short_cut,bounds,rows,*,construction=False,audit=None):
    model = stationary_extent_model(inst,graph.mask,box,short_cut,bounds,graph.fixed,graph.order,graph.marked_face)
    if model is None:
        require(not rows,"coordinate dual on an empty geometric domain")
        return None
    packet = rows if isinstance(rows,dict) else None
    if packet is not None:
        model = stationary_frame(model,packet["frame"],packet["cuts"])
        rows = packet["coordinates"]
    if audit is not None:
        audit(model)
    if packet is not None and "energy" in packet:
        cert = packet["energy"]
        check = sdp.certificate_bound if construction else sdp.replay_certificate
        bound = check(model,cert,sdp.energy_objective(model))
        require(bound>(0 if cert["farkas"] else inst.U),"frame model does not exclude this cell")
        return None
    support = model.box
    orbits = {o[0]:o for o in graph.edge_orbits()}
    for e,sign,certificate in rows:
        require(support is not None and type(e) is int and e in orbits and sign in (-1,1),
                "invalid stationary coordinate axis")
        objective = {model.variables["s"][e]:sign}
        bound = (sdp.certificate_bound if construction else sdp.replay_certificate)(model,certificate,objective)
        if certificate["farkas"]:
            require(bound>0,"stationary coordinate contradiction is not strict")
            support = None
        else:
            support = cap_edge_bound(support,orbits[e],sign,bound)
    return support


def stationary_extent_root(inst,mask,short_cut,args):
    path = CHECKPOINTS/f"stationary_extents_{mask}.json.gz"
    if path.exists():
        row = read_json(path)
    else:
        bounds,refs = tree_fragment_bounds(mask)
        row = {"size":N,"mask":mask,"contracted":True,"fragment_support":refs,
               "stationary_extents":[],"fragment_profiles":selected_profiles(mask) if args.fragment_profiles else []}
    graph,box = stored_moment_domain(inst,mask,short_cut,row)
    bounds = graph.fragment_bounds
    for rows in row["stationary_extents"]:
        box = stationary_extent_box(graph,inst,box,short_cut,bounds,rows,construction=True)
    root_path = CHECKPOINTS/f"moment_{N}_{mask}.json.gz"
    hint = (read_json(root_path)["dual"].get("suggested_split") or [None])[0] if root_path.exists() else None
    for _ in range(args.rounds):
        if stopping():
            return
        model = stationary_extent_model(inst,mask,box,short_cut,bounds)
        rows = []
        support = None if model is None else model.box
        if model is not None:
            orbits = sorted(graph.edge_orbits(),key=lambda o:(hint not in o,-len(o),o[0]))
            jobs = [(o,sign) for o in orbits for sign in (-1,1)]
            start = len(row["stationary_extents"])*args.nodes%len(jobs)
            for orbit,sign in (jobs[start:]+jobs[:start])[:args.nodes]:
                e = orbit[0]
                result = sdp.solve(model,objective={model.variables["s"][e]:sign},seconds=args.extent_seconds)
                if result.certificate is None:
                    continue
                bound = None if result.certificate["farkas"] else result.lower
                new = cap_edge_bound(support,orbit,sign,bound)
                if new!=support:
                    rows.append([e,sign,result.certificate])
                    support = new
                if support is None or stopping():
                    break
        if stopping():
            return
        row["stationary_extents"].append(rows)
        if support is None:
            proof = floor = None
        else:
            proof = graph.construct_colored_moment(
                inst,support,seconds=args.seconds_per_node,compact=True,localize=True,forces=True,
                covariance=args.force_covariance,angular=args.angular_moments,exterior=args.exterior_moments,
                contacts=args.contact_counts,spectral=args.spectral_moments)
            if proof is None:
                write_json(path,row)
                return
            floor = graph.colored_floor(inst,support,proof)
        row.update(dual=proof,lower=None if floor is None else str(floor))
        print(f"stationary extent {mask} round={len(row['stationary_extents'])} coordinate_duals={len(rows)} "
              f"floor={None if floor is None else float(floor)}",flush=True)
        if floor is None or floor>inst.U:
            publish_exclusion_json(mask,"symmetric",row)
            return
        write_json(path,row)
        remember_moment_root(mask,row)
        box = support


def marginal_sublevel(graph, inst, support, proof, short_cut, *, bands=None, disjoint=False):
    """Keep distances whose certified marginal penalty fits the energy budget."""
    costs = {}
    lower = graph.colored_floor(inst,support,proof,cell_costs=costs,bands=bands)
    slack = inst.U-lower
    if slack < 0:
        return None,None
    narrowed = []
    domains = []
    for edge,(lo,hi) in enumerate(support):
        start,end,values = costs[edge]
        width = (end-start)/len(values)
        keep = [i for i,v in enumerate(values) if v<=slack]
        if not keep:
            return None,None
        a,b = max(lo,start+width*keep[0]),min(hi,start+width*(1+keep[-1]))
        if a>b:
            return None,None
        if disjoint:
            runs = []
            for i in keep:
                if runs and runs[-1][1]==i:
                    runs[-1][1] = i+1
                else:
                    runs.append([i,i+1])
            prior = bands[edge] if bands is not None else [(lo,hi)]
            valid = [(max(lo,l,start+width*i),min(hi,h,start+width*j))
                     for i,j in runs for l,h in prior if max(lo,l,start+width*i)<=min(hi,h,start+width*j)]
            if not valid:
                return None,None
            a,b = valid[0][0],valid[-1][1]
            domains.append(valid)
        narrowed.append((a,b))
    box = trilateration_support(inst,graph.mask,tuple(narrowed),(),True,True)
    box = None if box is None else cap_fragment_support(inst,graph.mask,box,short_cut)
    if disjoint and box is not None:
        domains = tuple(tuple((max(a,l),min(b,h)) for l,h in valid if max(a,l)<=min(b,h))
                        for (a,b),valid in zip(box,domains,strict=True))
        if not all(domains):
            return None,None
    return box,domains if disjoint else None


def stored_moment_domain(inst,mask,short_cut,row,directory=None,verified_bounds=None):
    directory = ARCHIVES if directory is None else directory
    graph = ColoredMoments(inst.n,mask)
    graph.fragment_profiles = load_profiles(directory,row.get("fragment_profiles",[]),inst,short_cut,row.get("fragment_geometry",False))
    support = symmetric_support(inst,mask,short_cut)
    if row.get("contracted"):
        if "fragment_support" in row:
            bounds = verified_bounds
            if bounds is None:
                bounds = dict(table_bounds())
                for size,code,*rev in row["fragment_support"]:
                    fragment = read_json(fragment_moment_path(directory,size,code,*rev))
                    bounds[size,code] = max(bounds[size,code],F(fragment["lower"]))
            graph.fragment_bounds = bounds
            support = parent_moment_support(inst,mask,short_cut,bounds)
        else:
            support = cap_fragment_support(inst,mask,support,short_cut)
    for receipts in row.get("energy_extents",[]):
        require(support is not None and graph.fragment_bounds is not None,"invalid energy extent premise")
        support = energy_extent_box(inst,graph,support,graph.fragment_bounds,receipts)
    return graph,support


BUDGET_UNIT = 1<<26


def best_moment_root(mask):
    paths = [CHECKPOINTS/f"{stem}_{mask}.json.gz" for stem in
             (f"moment_{N}","stationary_extents","marginal","marginal_force")]
    records = (read_json(p) for p in paths if p.is_file())
    return max((r for r in records if r.get("dual") is not None and r.get("lower") is not None),
               key=lambda r:F(r["lower"]),default=None)


def remember_moment_root(mask,row):
    path = CHECKPOINTS/f"moment_{N}_{mask}.json.gz"
    if not path.exists() or F(row["lower"])>F(read_json(path)["lower"]):
        write_json(path,row)


def restored_moment_domain(inst,mask,short_cut,row,directory=None,verified_bounds=None,*,construction=False,audit=None):
    graph,box = stored_moment_domain(inst,mask,short_cut,row,directory,verified_bounds)
    for rows in row.get("stationary_extents",[]):
        require(box is not None and graph.fragment_bounds is not None,"invalid inherited coordinate premise")
        box = stationary_extent_box(graph,inst,box,short_cut,graph.fragment_bounds,rows,construction=construction,audit=audit)
    bands = None
    for proof in row.get("marginal_chain",[]):
        require(box is not None,"empty intermediate marginal budget")
        box,bands = marginal_sublevel(graph,inst,box,proof,short_cut,bands=bands,
                                       disjoint=row.get("disjoint_marginals") is True)
    return graph,box,bands


def rebase_geometry(previous,polynomial,box,labels):
    out = Counter()
    affine = {}
    for e in {edge for mon in polynomial for edge in mon}:
        a,b = previous[e]
        f = labels[e]
        lo,hi = box[f]
        affine[e] = (lo-a)/(b-a),(hi-lo)/(b-a),moment_code((f,))
    for edges,c in polynomial.items():
        if not edges:
            out[0] += c
            continue
        offset,span,key = affine[edges[0]]
        if len(edges)==1:
            out[0] += c*offset
            out[key] += c*span
        elif len(edges)==2:
            shift,width,other = affine[edges[1]]
            out[0] += c*offset*shift
            out[key] += c*span*shift
            out[other] += c*offset*width
            out[key+other] += c*span*width
        else:
            require(len(edges)<=4,"unsupported fragment polynomial degree")
            term = {0:c}
            for e in edges:
                a,b,k = affine[e]
                term = polynomial_product(term,{0:a,k:b})
            out.update(term)
    return {k:v for k,v in out.items() if v}


def projected_factors(factors,allowed):
    """Use orthogonal combinations that exactly annihilate the higher-degree labels."""
    unwanted = [k for k,ok in enumerate(allowed) if not ok and any(f[k] for f in factors)]
    if not unwanted or len(unwanted)>8:
        return
    group_size = len(unwanted)+4
    def primitive(v):
        d = gcd(*v) or 1
        return [x//d for x in v]
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b,strict=True))
    for start in range(0,len(factors),group_size):
        group = factors[start:start+group_size]
        axes = [[int(i==j) for j in range(len(group))] for i in range(len(group))]
        for k in unwanted:
            column = [row[k] for row in group]
            values = [dot(v,column) for v in axes]
            pivot = next((j for j,d in enumerate(values) if d),None)
            if pivot is not None:
                base = axes[pivot]
                axes = [primitive([values[pivot]*x-w*y for x,y in zip(v,base)])
                        if w else v for j,(v,w) in enumerate(zip(axes,values)) if j!=pivot]
        orthogonal = []
        for v in axes:
            for u,squared in orthogonal:
                coeff = dot(v,u)
                if coeff:
                    v = primitive([squared*x-coeff*y for x,y in zip(v,u)])
            squared = dot(v,v)
            if squared:
                orthogonal.append((v,squared))
                row = [dot(v,column) for column in zip(*group,strict=True)]
                require(all(row[k]==0 for k in unwanted),"projected square still contains higher-degree terms")
                yield row,squared


def paired_radial_monomial(edges):
    distinct = set(edges)
    return len(edges)<=2 or (len(edges)<=4 and (len(distinct)==1 or
                            len(distinct)==2 and all(edges.count(e)<=2 for e in distinct)))


def retained_geometry(graph,inst,support,proof,project=False,quartic=False,cap_premise=False):
    """Recover square and box terms in the receiving moment basis."""
    require(graph.mixtures is None and not proof.get("local_axes"),"geometric budget needs physical distance intervals")
    box = colored_support(support)
    degree,scale = proof["degree"],proof["scale"]
    ids,reps = graph.moment_orbits(graph.mask,degree)
    denom = scale**2*graph.n**2*16*4096**4
    negative = Counter()
    for pos,neg,w in proof["box"]:
        if len(pos)+len(neg)<=2 or quartic and paired_radial_monomial((*pos,*neg)):
            for mon,c in moment_box_product(pos,neg).items():
                negative[ids[mon]] -= w*c*(denom//scale)
    monomials = {moment_code(m) for d in range(1+degree//2) for m in combinations_with_replacement(range(graph.m),d)}
    linear = {0,*(moment_code((e,)) for e in range(graph.m))}
    scalar_codes = linear | ({moment_code((e,e)) for e in range(graph.m)} if quartic else set())
    for block in proof["squares"]:
        kind = block["kind"]
        if kind=="scalar":
            allowed = [all(code in scalar_codes for code,c in b) for b in block["basis"]]
        elif kind in ("edge_local","order_local","energy_local","star_energy_local","fragment_energy_local","virial_local"):
            allowed = [all(code==0 for code,c in b) for b in block["basis"]]
        elif kind in ("direction","center","tensor","area"):
            allowed = [all(label[1]==-1 for label,c in b) for b in block["basis"]]
        else:
            continue
        factors = [f for f in block["factors"] if all(not c or ok for c,ok in zip(f,allowed,strict=True))]
        if factors:
            graph.subtract_square(box,dict(block,factors=factors),ids,degree,denom,scale,monomials,negative,
                                  inst.U if inst.is_stationary or cap_premise else None)
        if quartic and kind in ("edge_local","order_local","energy_local","star_energy_local","fragment_energy_local","virial_local"):
            for f in block["factors"]:
                axes = {code for w,basis in zip(f,block["basis"],strict=True) if w for code,c in basis if c and code}
                if len(axes)==1 and axes<=linear:
                    partial = Counter()
                    graph.subtract_square(box,dict(block,factors=[f]),ids,degree,denom,scale,monomials,partial,
                                          inst.U if inst.is_stationary or cap_premise else None)
                    if all(not c or paired_radial_monomial(reps[j]) for j,c in partial.items()):
                        negative.update(partial)
        if project:
            mixed = [f for f in block["factors"] if any(c and not ok for c,ok in zip(f,allowed,strict=True))]
            for row,norm in projected_factors(mixed,allowed):
                contribution = Counter()
                graph.subtract_square(box,dict(block,factors=[row]),ids,degree,denom,scale,monomials,contribution,
                                      inst.U if inst.is_stationary or cap_premise else None)
                # Each normalized orbit monomial is nonnegative. Rounding each
                # coefficient down preserves the minorant and bounds its size.
                unit = 1<<36
                for k,c in contribution.items():
                    negative[k] -= (-c*unit//(denom*norm))*(denom//unit)
    out = Counter()
    group = graph.group()
    for i,negative_coefficient in negative.items():
        if negative_coefficient:
            mon = reps[i]
            require(len(mon)<=2 or quartic and paired_radial_monomial(mon),"retained term exceeds the receiving basis")
            images = {tuple(sorted(p[e] for e in mon)) for p in group}
            coefficient = F(-negative_coefficient,denom*len(images))
            for image in images:
                out[image] += coefficient
    return box,{m:c for m,c in out.items() if c}


def root_marginal_budget(inst,mask,short_cut,row,directory=None,verified_bounds=None,*,construction=False,audit=None,geometry=None):
    require(row["size"]==N and row["mask"]==mask and inst.is_stationary and set(row)<={
        "size","mask","dual","lower","contracted","fragment_support","fragment_profiles",
        "stationary_extents","energy_extents","marginal_chain","disjoint_marginals","fragment_geometry"},
        "unrelated marginal budget source")
    graph,box,bands = restored_moment_domain(inst,mask,short_cut,row,directory,verified_bounds,
                                            construction=construction,audit=audit)
    require(box is not None,"empty root should already be excluded")
    return conditional_moment_budget(graph,inst,box,row,bands,geometry)


def geometric_ancestors(parent):
    # Each entry is the separately proved inequality from one containing cell.
    return ({k:v for k,v in parent.items() if k!="ancestors"},*parent.get("ancestors",())[:1])


def inherit_cell_budget(graph,inst,box,row,bands,tree,prior,geometry):
    keys = [k for k in ("child_budget","secondary_budget") if k in row]
    if not keys:
        return prior,geometry
    require(len(keys)==1 and (keys[0]=="child_budget" or tree.get("ancestor_budgets") is True and geometry is not None),
            "invalid secondary cell budget")
    local = {} if tree.get("geometry_scope")=="branch" else None
    child = conditional_moment_budget(graph,inst,box,row[keys[0]],bands,local)
    if local is not None:
        if tree.get("ancestor_budgets") is True:
            local["ancestors"] = geometric_ancestors(geometry)
        geometry = local
    return (child if keys[0]=="child_budget" else prior),geometry


def conditional_moment_budget(graph,inst,box,row,bands,geometry=None,cap_premise=False):
    costs = {}
    floor = graph.colored_floor(inst,box,row["dual"],cell_costs=costs,bands=bands,cap_premise=cap_premise)
    require(floor==F(row["lower"]) and floor<=inst.U,"invalid conditional marginal budget")
    result = [None]*graph.m
    for orbit in graph.edge_orbits():
        a,b,values = costs[orbit[0]]
        # Every admissible cell has nonnegative excess; cells disjoint from a
        # proved marginal domain cannot contain a physical sublevel point.
        entry = (a,b,tuple(max(0,(v*BUDGET_UNIT).__floor__()) for v in values))
        for e in orbit:
            result[e] = entry
    budget = inst.U-floor,tuple(result)
    if geometry is not None:
        parent,poly = retained_geometry(graph,inst,box,row["dual"],cap_premise=cap_premise)
        geometry.update(box=parent,polynomial=poly,slack=budget[0],table=budget[1])
        if graph.edge_objective is None and graph.mixtures is None:
            geometry["energy_floor"] = floor
            scalar_tangent_factors(graph,row["dual"],geometry)
    return budget


def rebalance_moment_dual(graph,inst,box,proof,lower,bands=None):
    """Use existing box rows and univariate multipliers to tighten a rounded dual."""
    require(not proof.get("local_axes") and graph.mixtures is None,"rebalancing needs ordinary normalized coordinates")
    group = graph.group()
    @lru_cache(maxsize=None)
    def canonical(pos,neg):
        return min((tuple(sorted(p[e] for e in pos)),tuple(sorted(p[e] for e in neg))) for p in group)
    weights = Counter()
    for pos,neg,w in proof["box"]:
        weights[canonical(tuple(pos),tuple(neg))] += w
    # Opposite Bernstein factors with a shared prefix sum exactly to that
    # prefix: b*x + b*(1-x) = b, also after group averaging.
    for degree in range(proof["degree"],1,-1):
        for pos,neg in [key for key in weights if len(key[0])+len(key[1])==degree]:
            for e in set(pos):
                if not weights[pos,neg]:
                    break
                k = pos.index(e)
                sub = pos[:k]+pos[k+1:]
                sibling = canonical(sub,tuple(sorted((*neg,e))))
                w = min(weights[pos,neg],weights[sibling])
                if w:
                    weights[pos,neg] -= w
                    weights[sibling] -= w
                    weights[canonical(sub,neg)] += w
    # Retain the full contribution of edge-only nonnegative terms in the
    # exact univariate minimization.
    box_rows = [[list(p),list(n),w] for (p,n),w in weights.items() if w and len(set((*p,*n)))>1]
    squares = []
    for block in proof["squares"]:
        name = block["kind"]
        if name not in ("scalar","edge_local","energy_local","star_energy_local","fragment_energy_local",
                        "order_local","virial_local"):
            squares.append(block)
            continue
        kept = []
        for f in block["factors"]:
            poly = Counter()
            for c,basis in zip(f,block["basis"],strict=True):
                if c:
                    for mon,v in basis:
                        poly[mon] += c*v
            edges = set()
            for mon,c in poly.items():
                while mon and c and len(edges)<=1:
                    e = ((mon&-mon).bit_length()-1)//3
                    edges.add(e)
                    mon &= ~(7<<(3*e))
            if name=="scalar" and len(edges)<=1 or name=="edge_local" and edges<={block["edge"]} or not edges:
                continue
            kept.append(f)
        if kept:
            squares.append(dict(block,factors=kept))
    stripped = dict(proof,box=box_rows,squares=squares)
    residual,ids,reps,unit = graph.colored_floor(inst,box,stripped,bands=bands,residual_only=True)
    extra = Counter()
    for i in range(len(reps)-1,0,-1):
        mon = reps[i]
        if residual[i]>=-unit or len(set(mon))<2:
            continue
        available = int((-residual[i])//unit)
        divisors = {}
        for p,e in enumerate(mon):
            sub = mon[:p]+mon[p+1:]
            j = ids[moment_code(sub)]
            divisors[j] = sub,e
        def transfer(j,w):
            if w:
                sub,e = divisors[j]
                # x^sub (1-x_e) >= 0, before averaging over the stabilizer.
                extra[sub,e] += w
                residual[i] += w*unit
                residual[j] -= w*unit
        for j in sorted(divisors,key=lambda j:-residual[j]):
            w = min(available,max(0,int(residual[j]//unit)))
            transfer(j,w)
            available -= w
        each,remainder = divmod(available,len(divisors))
        for n,j in enumerate(divisors):
            transfer(j,each+int(n<remainder))
    marginals = [list(coeff) for coeff in proof["marginals"]]
    for orbit,coeff in zip(graph.edge_orbits(),marginals,strict=True):
        code = moment_code((orbit[0],))
        # Move the univariate residual into the exact radial minimization.
        for k in range(1,len(coeff)):
            coeff[k] -= round(F(residual[ids[k*code]],unit))
    trial = dict(stripped,box=[*box_rows,*([list(sub),[e],w] for (sub,e),w in extra.items())],marginals=marginals)
    improved = graph.colored_floor(inst,box,trial,bands=bands)
    return (trial,improved) if improved>lower else (proof,lower)


def rebalance_roots(inst,pending,short_cut):
    for mask in pending:
        if stopping():
            return
        source = best_moment_root(mask)
        if source is None:
            continue
        graph,box,bands = restored_moment_domain(inst,mask,short_cut,source,construction=True)
        old = F(source["lower"])
        proof,lower = rebalance_moment_dual(graph,inst,box,source["dual"],old,bands)
        row = dict(source,dual=proof,lower=str(lower))
        if lower>inst.U:
            publish_exclusion_json(mask,"symmetric",row)
        elif lower>old:
            remember_moment_root(mask,row)
        print(f"rebalanced root {mask} original={float(old):.9f} lower={float(lower):.9f}",flush=True)


def budget_indices(prior,a,b):
    lo,hi,values = prior
    count = len(values)
    return (max(0,((a-lo)*count/(hi-lo)).__ceil__()-1),
            min(count-1,((b-lo)*count/(hi-lo)).__floor__()))


def budget_minimum(prior,a,b):
    lo,hi,values = prior
    if a<lo or b>hi:
        return 0
    first,last = budget_indices(prior,a,b)
    return min(values[first:last+1])


def radial_budget_certificate(graph,index=0):
    return dict(mask=graph.mask,degree=4,scale=1,rank=[],box=[],squares=[],virial=0,
                marginals=[[0]*5 for _ in graph.edge_orbits()],energy_budget_weights=[[index,False,1]])


def budget_support(box,budget):
    if box is None or budget is None:
        return box
    available,table = budget
    limits = [budget_indices(t,a,b) for t,(a,b) in zip(table,box,strict=True)]
    if any(i>j for i,j in limits):
        return None
    minima = [min(t[2][i:j+1]) for t,(i,j) in zip(table,limits,strict=True)]
    spare = (available*BUDGET_UNIT).__floor__()-sum(minima)
    if spare<0:
        return None
    out = []
    for (a,b),(lo,hi,values),(i,j),m in zip(box,table,limits,minima,strict=True):
        while i<=j and values[i]>spare+m:
            i+=1
        while i<=j and values[j]>spare+m:
            j-=1
        if i>j:
            return None
        width = (hi-lo)/len(values)
        a,b = max(a,lo+i*width),min(b,lo+(j+1)*width)
        if a>b:
            return None
        out.append((a,b))
    return tuple(out)


@lru_cache(maxsize=2)
def quadratic_labels(count):
    return {moment_code(m):m for d in range(3) for m in combinations_with_replacement(range(count),d)}


def geometric_interval_budget(box,data):
    # Separate the cross terms of P(x) on the unit cube, retaining the
    # individual quadratic terms alongside their certified radial costs.
    count = len(box)
    domain = tuple((a,b if b>a else a+F(1,4096)) for a,b in box)
    labels = quadratic_labels(count)
    constant = F(0)
    linear,square = [F(0)]*count,[F(0)]*count
    pivots = []
    for (a,b),row in zip(domain,data["table"],strict=True):
        lo,hi,values = row
        first,last = budget_indices(row,a,b)
        if first>last:
            return None
        cheapest = min(values[first:last+1])
        selected = [j for j in range(first,last+1) if values[j]==cheapest]
        q = lo+(hi-lo)*F(2*sum(selected)+len(selected),2*len(values)*len(selected))
        pivots.append(max(F(0),min(F(1),(q-a)/(b-a))))
    for code,c in rebase_geometry(data["box"],data["polynomial"],domain,range(count)).items():
        mon = labels[code]
        if not mon:
            constant += c
        elif len(mon)==1:
            linear[mon[0]] += c
        else:
            i,j = mon
            if i==j:
                square[i] += c
            elif c<0:
                # xy <= x, y; choose by a radial pivot, splitting ties
                # equally so relabelings preserve the result.
                if pivots[i]==pivots[j]:
                    linear[i] += c/2
                    linear[j] += c/2
                else:
                    linear[i if pivots[i]<pivots[j] else j] += c
            elif pivots[i]+pivots[j]>1:
                # xy >= max(0,x+y-1).
                linear[i] += c
                linear[j] += c
                constant -= c
    table = []
    bins = 64
    for (a,b),l,d,source in zip(domain,linear,square,data["table"],strict=True):
        vertex = -l/(2*d) if d>0 else None
        values = []
        for j in range(bins):
            x,y = F(j,bins),F(j+1,bins)
            v = min(x*(l+d*x),y*(l+d*y))
            if vertex is not None and x<vertex<y:
                v = vertex*(l+d*vertex)
            cost = budget_minimum(source,a+(b-a)*x,a+(b-a)*y)
            values.append(cost+(BUDGET_UNIT*v).__floor__())
        table.append((a,b,tuple(values)))
    return data["slack"]-constant,tuple(table)


def contract_geometric_budgets(box,geometry,order):
    require(geometry is not None,"geometric interval contraction lacks its parent proof")
    for _ in range(2):
        previous = box
        for data in (geometry,*geometry.get("ancestors",())):
            box = budget_support(box,(data["slack"],data["table"]))
            if box is None:
                return None
            budget = geometric_interval_budget(box,data)
            if budget is None:
                return None
            box = budget_support(box,budget)
            if box is None:
                return None
        if order:
            box = loc._clip_order(box,order)
        if box is None or previous==box:
            break
    return box


def joint_radial_support(box,geometry,order):
    """Contract a box with positive combinations of its inherited radial budgets."""
    if box is None or not geometry.get("ancestors"):
        return box
    # On the same physical edge all ancestors see the same squared distance.
    # Taking the minimum after summing costs on a common bin keeps that fact.
    bins = 64
    grids = [tuple(a+(b-a)*j/bins for j in range(bins+1)) for a,b in box]
    profiles = []
    slacks = []
    for entry in (geometry,*geometry["ancestors"]):
        profile = [[budget_minimum(row,l,h) for l,h in zip(grid,grid[1:])]
                   for row,grid in zip(entry["table"],grids,strict=True)]
        profiles.append(profile)
        slacks.append((entry["slack"]*BUDGET_UNIT).__floor__())
    allowed = [[True]*bins for _ in box]
    for i,j in combinations(range(len(profiles)),2):
        for u,v in ((1,1),(1,4),(4,1)):
            costs = [[u*x+v*y for x,y in zip(left,right,strict=True)]
                     for left,right in zip(profiles[i],profiles[j],strict=True)]
            minima = [min(row) for row in costs]
            spare = u*slacks[i]+v*slacks[j]-sum(minima)
            if spare<0:
                return None
            for row,keep,minimum in zip(costs,allowed,minima,strict=True):
                ceiling = minimum+spare
                for k,cost in enumerate(row):
                    if cost>ceiling:
                        keep[k] = False
    out = []
    for keep,grid in zip(allowed,grids,strict=True):
        if not any(keep):
            return None
        first = keep.index(True)
        last = bins-keep[::-1].index(True)
        out.append((grid[first],grid[last]))
    return loc._clip_order(tuple(out),order)


def joint_force_root(inst,mask,short_cut):
    path = CHECKPOINTS/f"moment_{inst.n}_{mask}.json.gz"
    if not path.is_file():
        return
    row = read_json(path)
    proof = row["dual"]
    if not proof.get("force_projections") or proof.get("joint_force_errors") is True:
        return
    graph,support,bands = restored_moment_domain(inst,mask,short_cut,row,construction=True)
    proof["joint_force_errors"] = True
    floor = graph.colored_floor(inst,support,proof,bands=bands)
    print(f"joint force {mask} previous={float(F(row['lower'])):.9f} floor={float(floor):.9f}",flush=True)
    if floor>F(row["lower"]):
        row["lower"] = str(floor)
        if floor>inst.U:
            publish_exclusion_json(mask,"symmetric",row)
        else:
            write_json(path,row)


def marginal_root(inst,mask,short_cut,seconds,rounds,*,forces=False,exterior=False,angular=False,covariance=False):
    path = CHECKPOINTS/f"marginal_{'force_' if forces else ''}{mask}.json.gz"
    row = best_moment_root(mask)
    if row is None:
        return
    chain = row.setdefault("marginal_chain",[])
    disjoint = row.setdefault("disjoint_marginals",not chain)
    graph,support,bands = restored_moment_domain(inst,mask,short_cut,row,construction=True)
    require(support is not None,"empty intermediate marginal support")
    for _ in range(rounds):
        if stopping():
            return
        narrowed,domains = marginal_sublevel(graph,inst,support,row["dual"],short_cut,bands=bands,disjoint=disjoint)
        if narrowed == support and (domains==bands or (bands is None and domains==tuple((q,) for q in support))):
            print(f"marginal {mask} unchanged floor={float(F(row['lower'])):.8f}",flush=True)
            return
        old = row["dual"]
        if narrowed is None:
            proof = floor = None
        else:
            ratio = sum(float((b-a)/(h-l)) for (a,b),(l,h) in zip(narrowed,support,strict=True))/len(support)
            print(f"marginal {mask} round={len(chain)+1} mean_width_ratio={ratio:.4f}",flush=True)
            proof = graph.construct_colored_moment(inst,narrowed,seconds=seconds,compact=True,localize=True,
                                                  bands=domains,forces=forces,exterior=exterior,angular=angular,
                                                  covariance=covariance)
            if proof is None:
                return
            floor = graph.colored_floor(inst,narrowed,proof,bands=domains)
        chain.append(old)
        row.update(dual=proof,lower=None if floor is None else str(floor))
        if floor is None or floor>inst.U:
            publish_exclusion_json(mask,"symmetric",row)
            print(f"marginal {mask} excluded round={len(chain)}",flush=True)
            return
        write_json(path,row)
        remember_moment_root(mask,row)
        support,bands = narrowed,domains
        print(f"marginal {mask} floor={float(floor):.9f}",flush=True)


def symmetric_root(inst, mask, short_cut, seconds, extended=False, backend="clarabel", localize=False,
                   compact=False,*,spherical=False,forces=False,profiles=False,exterior=False,
                   angular=False,covariance=False,contacts=False,spectral=False,sparse_sextic=False,planes=False,
                   energy_coordinates=False,skip_unchanged=False,dilations=False,mixed_minors=False,energy_tensors=False,
                   virial_localizers=False,clique_minors=False,fragment_geometry=False,stretch_counts=False,joint_radial=False,
                   rank_distances=False,rank_envelope=False):
    graph = ColoredMoments(inst.n, mask)
    support = symmetric_support(inst, mask, short_cut)
    localize = localize or (backend=="dsdp" and inst.is_stationary)
    contracted = (backend=="dsdp" or compact or energy_coordinates) and inst.is_stationary
    metadata = {}
    if profiles:
        require(inst.n==N and inst.is_stationary,"fragment profiles apply to the stationary parent")
        refs = selected_profiles(mask)
        graph.fragment_profiles = load_profiles(ARCHIVES,refs,inst,short_cut,fragment_geometry)
        metadata["fragment_profiles"] = refs
        if fragment_geometry:
            metadata["fragment_geometry"] = fragment_geometry
    if contracted:
        bounds = dict(table_bounds())
        moments = available_fragment_moments()
        used = {(size,code) for size,code,_ in induced(N,mask,SIZES)
                if (size,code) in moments and bounds[size,code] is not None and
                F(moments[size,code]["lower"])>bounds[size,code]}
        for key in used:
            bounds[key] = F(moments[key]["lower"])
        metadata.update(contracted=True,fragment_support=publish_fragment_references(used,moments))
        graph.fragment_bounds = bounds
        support = parent_moment_support(inst,mask,short_cut,bounds)
        if support is None:
            publish_exclusion_json(mask,"symmetric",{"size":inst.n,"mask":mask,"dual":None,"lower":None,**metadata})
            return
    if energy_coordinates:
        require(graph.fragment_bounds is not None,"energy coordinates require parent fragment bounds")
        rounds = []
        for _ in range(4):
            receipts = propose_energy_extents(inst,graph,support,graph.fragment_bounds)
            narrowed = energy_extent_box(inst,graph,support,graph.fragment_bounds,receipts)
            if narrowed==support:
                break
            rounds.append(receipts)
            support = narrowed
            if support is None:
                break
        print(f"energy coordinates {mask} rounds={len(rounds)} exact_bounds={sum(map(len,rounds))}",flush=True)
        if rounds:
            metadata["energy_extents"] = rounds
        elif skip_unchanged:
            return
        if support is None:
            publish_exclusion_json(mask,"symmetric",{"size":inst.n,"mask":mask,"dual":None,"lower":None,**metadata})
            return
    lower = None
    if rank_envelope:
        receipt,lower = graph.radial_rank_envelope(inst,support,seconds)
    else:
        receipt = graph.construct_colored_moment(
            inst,support,seconds=seconds,extended=extended,backend=backend,localize=localize,compact=compact,
            spherical=spherical,forces=forces,exterior=exterior,angular=angular,covariance=covariance,
            contacts=contacts,spectral=spectral,sparse_sextic=sparse_sextic,planes=planes,dilations=dilations,
            mixed_minors=mixed_minors,energy_tensors=energy_tensors,virial_localizers=virial_localizers,
            clique_minors=clique_minors,stretch_counts=stretch_counts,joint_radial=joint_radial,rank_distances=rank_distances)
    if receipt is None:
        return
    if lower is None:
        lower = graph.colored_floor(inst, support, receipt)
    print(f"size={inst.n} mask={mask} exact_floor={base.round_down(lower)}", flush=True)
    row = {"size": inst.n, "mask":mask, "lower":str(lower), "dual":receipt}
    row.update(metadata)
    if inst.is_stationary and lower > inst.U:
        publish_exclusion_json(mask,"symmetric",row)
    else:
        path = CHECKPOINTS / f"moment_{inst.n}_{mask}.json.gz"
        if not path.exists() or F(read_json(path)["lower"]) < lower:
            write_json(path, row)


def tree_fragment_bounds(mask,size=N):
    bounds = dict(table_bounds())
    moments = available_fragment_moments()
    used = {(s,code) for s,code,_ in induced(size,mask,range(5,size)) if (s,code) in moments and
            bounds[s,code] is not None and F(moments[s,code]["lower"])>bounds[s,code]}
    for key in used:
        bounds[key] = F(moments[key]["lower"])
    return bounds,publish_fragment_references(used,moments)


def colored_cell_support(inst,mask,raw,fixed,short_cut,bounds,marked_face=None,orientation=None,budget=None):
    box = fragment_exclusion_support(inst,mask,raw,(),rank=True,prior=LOWER,short_cut=short_cut,
                                     radon=True,fragment_bounds=bounds)
    if box is None:
        return None
    box = trilateration_support(inst,mask,box,(),True,True,orientation=orientation,budget=budget)
    return None if box is None else cap_fragment_support(inst,mask,box,short_cut,fixed,marked_face)


def tree_cell_support(inst,mask,raw,fixed,short_cut,bounds,mark,sign,prior,tree):
    orientation = None
    if tree.get("signed_trilateration") is True:
        require(mark is not None,"signed trilateration needs a covered height pattern")
        raw = budget_support(raw,prior)
        if raw is None:
            return None
        face,guests,*rest = mark
        free = [v for v in range(N) if v not in face]
        if rest:
            negative = set(rest[0])
            guests = sorted((*guests,*negative))
        else:
            negative = {guests[0]} if sign<0 else set()
        pivot = free.index(guests[0])
        patterns = tuple(bits for bits in range(1<<(len(free)-1)) if
                         all((((bits>>free.index(v))^(bits>>pivot))&1)==((v in negative)!=(guests[0] in negative))
                             for v in guests))
        require(patterns,"uncovered mirror placement")
        orientation = face,patterns,True,True
    box = colored_cell_support(inst,mask,raw,fixed,short_cut,bounds,mark,orientation,prior)
    return budget_support(box,prior)


def colored_children(mask,box,fixed,order,edge,cut,maximum,marked_face=None,n=N):
    left,right = loc._child_boxes(box,edge,cut)
    axes = tuple(sorted(set((*fixed,edge))))
    if not maximum:
        return (left,axes,order),(right,axes,order)
    graph = ColoredMoments(n,mask,fixed=fixed)
    graph.marked_face = marked_face
    orbit = next(o for o in graph.edge_orbits() if edge in o)
    require(all(box[f]==box[edge] for f in orbit),"maximum split needs an invariant parent box")
    # Either the whole orbit is below the cut, or a relabeling in the
    # current stabilizer puts a largest edge at the distinguished index.
    left = tuple((a,cut) if f in orbit else (a,b) for f,(a,b) in enumerate(box))
    comparisons = tuple(dict.fromkeys((*order,*((edge,f) for f in orbit if f!=edge))))
    return (left,fixed,order),(right,axes,comparisons)


def colored_tree_roots(mask,raw,segments,ordered_axes=()):
    require(type(segments) is int and 0<=segments<=16,"invalid diameter partition")
    if ordered_axes:
        require(not segments,"incompatible diameter and ordered root domains")
        fixed = ()
        order = []
        for e in ordered_axes:
            require(type(e) is int and 0<=e<len(raw),"invalid ordered root edge")
            orbit = next(o for o in ColoredMoments(N,mask,fixed=fixed).edge_orbits() if e in o)
            require(len(orbit)>1,"ordered root axis is already fixed")
            # Relabel a largest member of this orbit to e. Earlier comparisons
            # are preserved by the stabilizer of the previously chosen edges.
            order.extend((e,f) for f in orbit if f!=e)
            fixed = (*fixed,e)
        return [(0,raw,fixed,tuple(order))]
    if not segments:
        return [(0,raw,(),())]
    graph = ColoredMoments(N,mask)
    weak = [e for e in range(graph.m) if mask>>e&1] or list(range(graph.m))
    cases = []
    for orbit in graph.edge_orbits():
        e = orbit[0]
        if e not in weak:
            continue
        a,b = raw[e]
        order = tuple((e,f) for f in weak if e!=f)
        for j in range(segments):
            l,h = a+(b-a)*F(j,segments),a+(b-a)*F(j+1,segments)
            box = list(raw)
            for f in weak:
                box[f] = (box[f][0],min(box[f][1],h))
            box[e] = (l,h)
            if all(v<=w for v,w in box):
                cases.append((tuple(box),(e,),order))
    require(cases,"no diameter orbit covers the graph")
    # A largest weak edge can be sent to its orbit representative. Heap
    # indices at the same level give each covered case its own subtree.
    first = (1<<(len(cases)-1).bit_length())-1
    return [(first+i,*case) for i,case in enumerate(cases)]


def radial_domains(box,costs,limits,previous=None):
    out,domains = [],[]
    for e,(lo,hi) in enumerate(box):
        a,b,values = costs[e]
        width = (b-a)/len(values)
        segments = []
        for i,excess in enumerate(values):
            # All the other physical edges contribute nonnegative excess.
            if excess>limits[e]:
                continue
            left,right = max(lo,a+i*width),min(hi,a+(i+1)*width)
            if left<=right:
                if segments and left<=segments[-1][1]:
                    segments[-1] = segments[-1][0],max(right,segments[-1][1])
                else:
                    segments.append((left,right))
        if previous is not None:
            segments = [(max(a,c),min(b,d)) for a,b in segments for c,d in previous[e] if max(a,c)<=min(b,d)]
        if not segments:
            return None,None
        out.append((segments[0][0],segments[-1][1]))
        domains.append(tuple(segments))
    return tuple(out),tuple(domains)


def marginal_radon_obstruction(box,costs,bands,remaining,n):
    """Test whether five-point geometry requires more radial slack than is available."""
    for hits in (1,2,3):
        limit = remaining/hits
        clauses = set()
        choices = []
        can_leave = 0
        for e,allowed in enumerate(bands):
            if hits==1:
                low_cost = allowed
            else:
                _,parts = radial_domains((box[e],),(costs[e],),(limit,),(allowed,))
                low_cost = parts[0] if parts is not None else ()
            if not low_cost:
                clauses.add(1<<e)
            if tuple(low_cost)!=tuple(allowed):
                can_leave |= 1<<e
            choices.append(tuple(((a*4096).__floor__(),(b*4096).__ceil__()) for a,b in low_cost))
        if len(clauses)>=hits:
            return True
        for edges in five_edge_sets(n):
            parts = [choices[e] for e in edges]
            if not all(parts):
                continue
            hull = tuple((min(l for l,_ in p),max(h for _,h in p)) for p in parts)
            if not excluded_five_box(hull):
                count = 1
                for p in parts:
                    count *= len(p)
                if count==1 or count>32 or any(not excluded_five_box(domain) for domain in product(*parts)):
                    continue
            # Every physical configuration must leave a low-cost interval on
            # at least one of these edges. Shared endpoints are kept on both
            # sides throughout the interval and integer hull calculations.
            clause = sum(1<<e for e in edges)&can_leave
            if not clause:
                return True
            clauses.add(clause)
            if contact_hit_count(clauses)>=hits:
                # Each off-band edge costs strictly more than remaining/hits.
                return True
    return False


def local_marginal_domain(graph,inst,box,proof,bands=None,*,radon=False):
    costs = {}
    lower = graph.colored_floor(inst,box,proof,cell_costs=costs,bands=bands)
    require(lower<=inst.U,"intermediate marginal proof already closes its cell")
    clipped,domains = radial_domains(box,costs,[inst.U-lower]*len(box),bands)
    if radon and clipped is not None and marginal_radon_obstruction(clipped,costs,domains,inst.U-lower,inst.n):
        return None,None
    return clipped,domains


def budget_domains(box,budget):
    require(budget is not None,"unattached radial budget bands")
    if box is None:
        return None,None
    slack,table = budget
    minima = [budget_minimum(t,a,b) for t,(a,b) in zip(table,box,strict=True)]
    remaining = (slack*BUDGET_UNIT).__floor__()-sum(minima)
    if remaining<0:
        return None,None
    return radial_domains(box,table,[remaining+m for m in minima])


def cell_coordinate_bounds(graph,inst,box,short_cut,limit,seconds,hint,frame=False):
    model = stationary_extent_model(inst,graph.mask,box,short_cut,graph.fragment_bounds,graph.fixed,graph.order,graph.marked_face)
    if model is None:
        return None,[]
    support = model.box
    rows = []
    receipt = rows
    if frame:
        points = fit_stationary_frame(graph.mask,support)
        cuts = [[e,*r] for e,(a,b) in enumerate(colored_support(support)) for r in sampled_quadratics(a,b)]
        model = stationary_frame(model,points,cuts)
        receipt = {"frame":points,"cuts":cuts,"coordinates":rows}
        proposal = sdp.solve(model,objective=sdp.energy_objective(model),seconds=seconds)
        if proposal.certificate is not None and proposal.lower>(0 if proposal.certificate["farkas"] else inst.U):
            receipt["energy"] = proposal.certificate
            return None,receipt
    orbits = sorted(graph.edge_orbits(),key=lambda o:(
        hint not in o,not any(e in graph.fixed for e in o),-(box[o[0]][1]-box[o[0]][0])))
    for orbit,sign in [(o,s) for o in orbits for s in (-1,1)][:limit]:
        e = orbit[0]
        proposal = sdp.solve(model,objective={model.variables["s"][e]:sign},seconds=seconds)
        if proposal.certificate is None:
            continue
        value = None if proposal.certificate["farkas"] else proposal.lower
        narrowed = cap_edge_bound(support,orbit,sign,value)
        if narrowed!=support:
            rows.append([e,sign,proposal.certificate])
            support = narrowed
        if support is None:
            break
    return support,receipt


def packed_colored_tree(tree,roots):
    recovered = tree.get("recovered_leaves",{})
    proposals = ("checked_split_duals","scanned_rank_roots","scanned_bundle_roots","polished_shell_roots",
                 "polished_maximum_roots","polished_bin_roots")
    if not recovered:
        return {k:v for k,v in tree.items() if k not in proposals}
    # Keep the original proposal checkpoint, including the older descendants.
    # Only reachable proofs belong in the standalone exclusion archive.
    nodes = {}
    pending = list(roots)
    while pending:
        i = pending.pop()
        key = str(i)
        row = recovered.get(key,tree["nodes"][key])
        nodes[key] = row
        if "split" in row:
            pending.extend((2*i+1,2*i+2))
    return {**{k:v for k,v in tree.items() if k not in ("nodes","recovered_leaves",*proposals)},"nodes":nodes}


def colored_frontier_counts(tree,roots):
    total,closed = 0,0
    for root in roots:
        missing = 0
        pending = [root]
        while pending:
            i = pending.pop()
            key = str(i)
            row = tree.get("recovered_leaves",{}).get(key,tree["nodes"].get(key))
            if row is None:
                missing += 1
            elif "split" in row:
                pending.extend((2*i+1,2*i+2))
        total += missing
        closed += missing==0
    return closed,total


def intersect_frontiers(mask,left,right,transferred=False,labels=False,spatial=False):
    """Pair the covers in a common labeling, respecting both lists of order constraints."""
    # Each tree has chosen its representatives independently. A physical survivor
    # must therefore occur in an intersection after some full graph automorphism.
    # Distinct relative labelings often give exactly the same box in one
    # source's own coordinates. Its certified contraction is then identical.
    geometries = {id(entry[5]):entry[5] for cover in (left,right) for entry in cover
                  if spatial and entry[5] is not None}
    @lru_cache(maxsize=384)
    def narrow(key,box,order):
        return contract_geometric_budgets(box,geometries[key],order)
    for action in ColoredMoments(N,mask).group():
        inverse = tuple(action.index(e) for e in range(len(action)))
        for j,second,other_order,*right_data in right:
            mapped = tuple(second[k] for k in inverse)
            order = tuple((action[e],action[f]) for e,f in other_order)
            second_budgets = [(slack,tuple(table[k] for k in inverse)) for slack,table in right_data[0]] if transferred else ()
            for i,first,first_order,*left_data in left:
                if any(a>d or c>b for (a,b),(c,d) in zip(first,mapped,strict=True)):
                    continue
                box = tuple((max(a,c),min(b,d)) for (a,b),(c,d) in zip(first,mapped,strict=True))
                together = tuple(sorted(set((*first_order,*order))))
                box = loc._clip_order(box,together)
                if box is not None and transferred:
                    for _ in range(2):
                        previous = box
                        for budget in (*left_data[0],*second_budgets):
                            box = budget_support(box,budget)
                            if box is None:
                                break
                        if box is not None:
                            box = loc._clip_order(box,together)
                        if box is None or box==previous:
                            break
                if box is not None and spatial:
                    require(transferred,"spatial overlap lacks its radial premises")
                    for _ in range(2):
                        previous = box
                        if left_data[2] is not None:
                            box = narrow(id(left_data[2]),box,together)
                        if box is not None and right_data[2] is not None:
                            other = tuple(box[e] for e in action)
                            right_order = tuple((inverse[e],inverse[f]) for e,f in together)
                            other = narrow(id(right_data[2]),other,right_order)
                            box = None if other is None else tuple(other[k] for k in inverse)
                        if box is None or box==previous:
                            break
                if box is not None:
                    if labels:
                        yield i,j,together,box,inverse
                    else:
                        yield i,j,together,box


def canonical_intersection_cells(mask,left,right,transferred=False):
    group = ColoredMoments(N,mask).group()
    actions = [(p,tuple(p.index(e) for e in range(len(p)))) for p in group]
    unique = set()
    count = 0
    for _,_,order,box in intersect_frontiers(mask,left,right,transferred):
        count += 1
        unique.add(min((tuple(box[e] for e in inverse),tuple(sorted((p[e],p[f]) for e,f in order)))
                       for p,inverse in actions))
    # A containing physical box with weaker comparisons already covers its subcell.
    covered = []
    for box,order in sorted(unique,key=lambda item:(-sum(b-a for a,b in item[0]),len(item[1]),item)):
        comparisons = frozenset(order)
        if any(base_order<=comparisons and all(l<=a<=b<=h for (a,b),(l,h) in zip(box,larger,strict=True))
               for larger,base_order in covered):
            continue
        covered.append((box,comparisons))
    cells = [[[[str(a),str(b)] for a,b in box],[list(edge) for edge in sorted(order)]] for box,order in covered]
    return count,cells


@lru_cache(maxsize=2048)
def coarse_frontier_excess(source,a,b,minimum):
    width = (b-a)/32
    return tuple(max(0,budget_minimum(source,a+j*width,a+(j+1)*width)-minimum) for j in range(32))


def frontier_energy_profile(box,sources,inverse):
    # A source inequality is E >= floor + sum of the per-edge excess.
    # Transfer its strongest box floor and conservatively coarsen its excess bins.
    if not sources:
        return None
    scores = []
    for floor,table in sources:
        minima = tuple(budget_minimum(table[k],a,b) for k,(a,b) in zip(inverse,box,strict=True))
        scores.append((floor+F(sum(minima),BUDGET_UNIT),minima,table))
    floor,minima,source = max(scores,key=lambda v:v[0])
    tables = []
    for k,(a,b),minimum in zip(inverse,box,minima,strict=True):
        tables.append(list(coarse_frontier_excess(source[k],a,b,minimum)))
    return [(floor*BUDGET_UNIT).__floor__(),tables]


def separated_frontier_profiles(mask,box,geometry):
    """Transfer geometric energy inequalities from a source leaf to any smaller overlap."""
    graph = ColoredMoments(N,mask)
    graph.geometry_budget = geometry
    domain = tuple((a,b if b>a else a+F(1,4096)) for a,b in box)
    result = []
    for index,data in enumerate((geometry,*geometry.get("ancestors",()))):
        if "energy_floor" not in data:
            continue
        require(data["energy_floor"]+data["slack"]==UPPER,"frontier energy uses a different ceiling")
        kinds = ("separated","separated_radial") if data.get("scalar_tangents") else ("separated",)
        for kind in kinds:
            floor,table = graph.separated_energy_budget(domain,index,kind)
            # Normalize each row to a nonnegative cost. This preserves the
            # lower bound if a padded boundary cell extends beyond the table.
            minima = [min(row[2]) for row in table]
            result.append((floor+F(sum(minima),BUDGET_UNIT),
                           tuple((a,b,tuple(x-m for x in values)) for (a,b,values),m in zip(table,minima,strict=True))))
    return result


def intersection_energy_cells(mask,left,right,spatial=False):
    group = ColoredMoments(N,mask).group()
    actions = [(p,tuple(p.index(e) for e in range(len(p)))) for p in group]
    ldata = {item[0]:item[4] for item in left}
    rdata = {item[0]:item[4] for item in right}
    grouped = {}
    count = 0
    for i,j,order,box,from_right in intersect_frontiers(mask,left,right,True,labels=True,spatial=spatial):
        count += 1
        cell,comparisons,inverse = min((tuple(box[k] for k in inv),tuple(sorted((p[e],p[f]) for e,f in order)),inv)
                                       for p,inv in actions)
        key = cell,comparisons
        incoming = [frontier_energy_profile(cell,ldata[i],inverse),
                    frontier_energy_profile(cell,rdata[j],tuple(from_right[k] for k in inverse))]
        if key not in grouped:
            grouped[key] = incoming
        else:
            for k,profile in enumerate(incoming):
                prev = grouped[key][k]
                if profile is None or prev is None:
                    grouped[key][k] = None
                else:
                    # The same geometric box can come from different proven sublevels.
                    # Each retained inequality must hold on their union.
                    prev[0] = min(prev[0],profile[0])
                    prev[1] = [list(map(min,x,y)) for x,y in zip(prev[1],profile[1],strict=True)]
    return count,[[[[str(l),str(h)] for l,h in cell],list(map(list,order)),[v for v in profiles if v is not None]]
                  for (cell,order),profiles in sorted(grouped.items())]


def intersection_geometry(tree,root,geometry):
    joint = tree.get("intersection_cover",{})
    if joint.get("energy_profiles") is not True:
        return geometry
    cells = joint["cells"]
    first = (1<<(len(cells)-1).bit_length())-1
    encoded,_,profiles = cells[root-first]
    box = tuple((F(l),F(h)) for l,h in encoded)
    domain = tuple((a,b if b>a else a+F(1,4096)) for a,b in box)
    sources = []
    for floor,rows in profiles:
        energy = F(floor,BUDGET_UNIT)
        table = tuple((a,b,tuple(v)) for (a,b),v in zip(domain,rows,strict=True))
        sources.append(dict(box=domain,polynomial={},slack=UPPER-energy,table=table,energy_floor=energy))
    if geometry is None:
        if not sources:
            return None
        return dict(sources[0],ancestors=tuple(sources[1:]))
    return dict(geometry,ancestors=(*sources,*geometry.get("ancestors",())))


def enclosing_frame_support(inst,mask,hull,short_cut,bounds,prior):
    require(inst.is_stationary and inst.n==N,"enclosing frame needs the stationary parent")
    fixed = tuple(range(len(hull)))
    graph = ColoredMoments(N,mask,fixed=fixed)
    graph.fragment_bounds = bounds
    support = budget_support(hull,prior)
    if support is not None:
        support = colored_cell_support(inst,mask,support,fixed,short_cut,bounds)
    return graph,support


def enclosing_moment_graph(mask,tree,members,box,global_geometry):
    """Use only order comparisons and radial minorants valid for every member."""
    cells = tree["intersection_cover"]["cells"]
    first = (1<<(len(cells)-1).bit_length())-1
    require(1<=len(members)<=16 and all(type(i) is int and first<=i<first+len(cells) for i in members)
            and len(set(members))==len(members),"invalid enclosing moment roots")
    sources = [cells[i-first] for i in members]
    order = set.intersection(*(set(map(tuple,cell[1])) for cell in sources))
    hull = colored_support(box)
    require(all(a<b for a,b in hull),"degenerate enclosing moment domain")
    merged = []
    profiles = [intersection_geometry(tree,i,None) for i in members]
    chains = [() if g is None else (g,*g.get("ancestors",())) for g in profiles]
    for column in zip(*chains):
        table = []
        for e,(a,b) in enumerate(hull):
            step = (b-a)/32
            values = [min(budget_minimum(data["table"][e],a+j*step,a+(j+1)*step) for data in column)
                      for j in range(32)]
            table.append((a,b,tuple(values)))
        floor = min(data["energy_floor"] for data in column)
        merged.append(dict(box=hull,polynomial={},slack=UPPER-floor,table=tuple(table),energy_floor=floor))
    # A noninvariant transferred profile must also be fixed by the group
    # used for averaging the receiving colored moment.
    stabilizer = ColoredMoments(N,mask).group()
    fixed = []
    while True:
        bad = [p for p in stabilizer if any(box[e]!=box[f] or any(g["table"][e]!=g["table"][f] for g in merged)
                                            for e,f in enumerate(p)) or {(p[e],p[f]) for e,f in order}!=order]
        if not bad:
            break
        e = max(range(len(box)),key=lambda j:(sum(p[j]!=j for p in bad),-sum(p[j]!=j for p in stabilizer)))
        fixed.append(e)
        stabilizer = [p for p in stabilizer if p[e]==e]
    graph = ColoredMoments(N,mask,fixed=tuple(fixed))
    graph.order = tuple(sorted(order))
    if global_geometry is not None:
        graph.geometry_budget = dict(global_geometry,ancestors=(*merged,*global_geometry.get("ancestors",())))
    elif merged:
        graph.geometry_budget = dict(merged[0],ancestors=tuple(merged[1:]))
    return graph


def enclosing_fragment_domain(graph,inst,box,short_cut,costs,bins,proper):
    if graph.geometry_budget is not None:
        box = contract_geometric_budgets(box,graph.geometry_budget,graph.order)
    if box is not None and graph.maximum_covers:
        box = maximum_fragment_support(inst,graph.mask,box,graph.maximum_covers,graph.fragment_bounds,packing=True)
    if box is not None:
        box = local_fragment_support(graph,inst,box,short_cut,costs,graph.maximum_covers,bins)
    if box is not None and proper:
        box,_ = proper_frontier_support(graph,inst,box,short_cut,proper)
        if box is not None:
            box = proper_frontier_domains(graph,inst,box,short_cut,proper,ordered=True)
    return box


def partition_nearby_roots(pending,covered,maximum):
    remaining = {entry[0]:entry[1] for entry in pending if entry[0] not in covered}
    while remaining:
        first = min(remaining)
        hull = remaining.pop(first)
        members = [first]
        while remaining and len(members)<maximum:
            def excess(i):
                return sum(max(0.,float(a-l),float(h-b)) for (a,b),(l,h) in zip(hull,remaining[i],strict=True))
            i = min(remaining,key=lambda j:(excess(j),j))
            box = remaining.pop(i)
            hull = tuple((min(a,l),max(b,h)) for (a,b),(l,h) in zip(hull,box,strict=True))
            members.append(i)
        yield members,hull


def colored_tree(inst,mask,short_cut,seconds,budget,wall,*,forces=False,profiles=False,inherit=False,
                 maximum=False,covariance=False,angular=False,exterior=False,contacts=False,spectral=False,
                 diameter_bins=0,planes=False,cell_marginals=False,ordered_axes=0,energy_tensors=False,
                 cell_coordinates=0,coordinate_seconds=4,marked_pair=False,virial_localizers=False,geometric_splits=False,
                 nearby_refinement=None,marginal_gap=None,cell_rays=False,sparse_box_cuts=False,penalty_orbits=0,
                 penalty_divisor=3,budget_bands=False,descendant_budgets=False,height_partition=False,breadth=False,
                 normal_volume_forces=False,signed_trilateration=False,rebalance=False,repair_only=False,geometric_budget=False,
                 frame_extents=False,clique_minors=False,ancestor_budgets=False,mean_bins=0,polish_splits=False,fragment_geometry=False,
                 shell_cut=None,shell_kind="weak",mixed_minors=False,contract_geometry=False,cell_fragments=False,
                 strong_maximum=None,stretch_counts=False,joint_radial=False,strong_bin=None,rank_distances=False,
                 rank_envelope=False,rank_only=False,outer_shell=None,resume_radial=False,scan_shell_ranks=False,scan_shell_bundles=False,
                 roots_only=False,bin_costs=False,sparse_sextic=False,fragment_gradients=False,joint_frontier=False,
                 transport_forces=False,weighted_rank=False,scaled_fragments=False,fragment_tree_costs=False,star_shell=None,
                 near_first=False,energy_partition=False,energy_level=None,scan_frame_groups=0,group_moments=False,six_maximum=False,
                 six_energy=None,embedded_cover=None,propagate_cover=None,paired_energies=False):
    threshold_tag = "" if penalty_divisor==3 else f"div{penalty_divisor}_"
    variant = ("tri_" if signed_trilateration else "")+("normal_" if normal_volume_forces else "")+("bands_" if budget_bands else "")+(f"penalty{penalty_orbits}_{threshold_tag}" if penalty_orbits else "")+("height_" if height_partition else "face_" if marked_pair else "")+(f"ordered{ordered_axes}_" if ordered_axes else "")+(f"diameter{diameter_bins}_" if diameter_bins else "")+("max_" if maximum else "")+("budget_" if inherit else "force_" if forces else "")
    path = CHECKPOINTS/f"colored_{variant}tree_{mask}.json.gz"
    if mean_bins:
        path = CHECKPOINTS/f"colored_mean{mean_bins}_{variant}tree_{mask}.json.gz"
    if shell_cut is not None:
        shell_name = "shell" if shell_kind=="weak" else "strong_shell"
        path = CHECKPOINTS/f"colored_{shell_name}{shell_cut.numerator}_{shell_cut.denominator}_{variant}tree_{mask}.json.gz"
    if strong_maximum is not None:
        path = CHECKPOINTS/f"colored_strongmax{strong_maximum.numerator}_{strong_maximum.denominator}_{variant}tree_{mask}.json.gz"
    if outer_shell is not None:
        path = CHECKPOINTS/f"colored_shellcensus{outer_shell.numerator}_{outer_shell.denominator}_{variant}tree_{mask}.json.gz"
    if star_shell is not None:
        path = CHECKPOINTS/f"colored_starshell{star_shell.numerator}_{star_shell.denominator}_{variant}tree_{mask}.json.gz"
    if six_maximum:
        tag = "" if six_energy is None else f"energy{six_energy.numerator}_{six_energy.denominator}_"
        path = CHECKPOINTS/f"colored_sixmax_{tag}{variant}tree_{mask}.json.gz"
    if embedded_cover is not None:
        s,c = embedded_cover
        path = CHECKPOINTS/f"colored_embedded{s}_{c}_{variant}tree_{mask}.json.gz"
    if energy_partition:
        tag = "energy_" if energy_level is None else f"energy{energy_level.numerator}_{energy_level.denominator}_"
        path = path.with_name("colored_"+tag+path.name.removeprefix("colored_"))
    if rank_only or resume_radial:
        path = path.with_name("radial_"+path.name)
    if joint_frontier:
        path = path.with_name("intersection_"+path.name)
    frozen = None
    if path.exists():
        tree,frozen = read_colored_journal(path)
        bounds = dict(table_bounds())
        for size,code,*rev in tree["fragment_support"]:
            row = read_json(fragment_moment_path(ARCHIVES,size,code,*rev))
            bounds[size,code] = max(bounds[size,code],F(row["lower"]))
    else:
        if repair_only:
            return
        bounds,refs = tree_fragment_bounds(mask)
        tree = {"mask":mask,"fragment_support":refs,"nodes":{}}
        if joint_frontier:
            tree["intersection_cover"] = read_json(CHECKPOINTS/f"frontier_intersection_{mask}.json.gz")
            if tree["intersection_cover"].get("energy_profiles") is True:
                tree["padded_intersection_points"] = True
    if "intersection_cover" in tree and frozen is None:
        frozen = freeze_intersection(mask,tree["intersection_cover"])
    def checkpoint():
        payload = tree
        if frozen is not None:
            payload = {k:v for k,v in tree.items() if k!="intersection_cover"}
            payload["frozen_intersection"] = frozen
        # The independently replayed exclusion keeps the complete proof. A
        # proposal journal writes only its evolving nodes and small metadata.
        write_json(path,payload,level=2)
    if profiles and "fragment_profiles" not in tree:
        tree["fragment_profiles"] = selected_profiles(mask)
    if maximum:
        tree["orbit_maximum"] = True
    if diameter_bins:
        tree["diameter_bins"] = diameter_bins
    if budget_bands:
        tree["budget_bands"] = True
    if geometric_budget:
        require(inherit,"geometric slack requires an inherited root dual")
        if not tree.get("geometric_budget"):
            tree["geometry_scope"] = "branch"
        tree["geometric_budget"] = True
    if ancestor_budgets:
        require(tree.get("geometry_scope")=="branch","ancestor budgets need branch geometry")
        tree["ancestor_budgets"] = True
    if signed_trilateration:
        tree["signed_trilateration"] = True
    if fragment_geometry:
        require(profiles,"induced quadratic geometry requires proved fragment profiles")
        if tree.get("fragment_geometry") not in ("projected","radial_quartic") or fragment_geometry=="radial_quartic":
            tree["fragment_geometry"] = fragment_geometry
    profile_map = load_profiles(ARCHIVES,tree.get("fragment_profiles",[]),inst,short_cut,tree.get("fragment_geometry",False))
    if cell_fragments:
        require(profile_map,"cell fragment bounds require fragment profiles")
        tree["cell_fragment_costs"] = True
    fragment_costs = (load_fragment_costs(ARCHIVES,tree["fragment_profiles"],inst,short_cut)
                      if tree.get("cell_fragment_costs") is True else {})
    if cell_fragments and not tree.get("maximum_fragment_covers"):
        refs = selected_maximum_covers(mask)
        if refs:
            tree["maximum_fragment_covers"] = refs
    max_covers = maximum_cover_data(ARCHIVES,tree.get("maximum_fragment_covers",()))
    if bin_costs:
        require(cell_fragments,"bin profiles require cell fragment floors")
        tree["fragment_bin_costs"] = True
    bin_sources = (fragment_bin_sources(ARCHIVES,tree.get("maximum_fragment_covers",()),inst,short_cut)
                   if tree.get("fragment_bin_costs") is True else {})
    if fragment_tree_costs and not tree.get("proper_fragment_trees"):
        tree["proper_fragment_trees"] = selected_proper_frontiers(mask)
    proper_sources = proper_frontier_data(ARCHIVES,tree.get("proper_fragment_trees",()))
    if embedded_cover is not None and "embedded_cover" not in tree:
        key = tuple(embedded_cover)
        s,c = key
        eligible = [(len(leaves),index) for index,(cap,leaves,_) in enumerate(proper_sources.get(key,()))
                    if any(code==c and fragment_ceiling(mask,c,edges)<cap for _,code,edges in induced(N,mask,(s,)))]
        if not eligible:
            print(f"no certified low-energy {s}-point cover for {mask} with fragment {c}",flush=True)
            return
        tree["embedded_cover"] = [s,c,min(eligible)[1]]
    if propagate_cover is not None and "paired_fragment_projection" not in tree:
        s,c = propagate_cover
        ceilings = [fragment_ceiling(mask,c,edges) for _,code,edges in induced(N,mask,(s,)) if code==c]
        require(ceilings,"the requested projection fragment does not occur in this graph")
        ceiling = min(ceilings)
        def choose_cover(sources):
            return min(((len(leaves),j) for j,(cap,leaves,_) in enumerate(sources.get((s,c),()))
                        if ceiling<cap),default=None)
        choice = choose_cover(proper_sources)
        if choice is None:
            # Older nodes replay against their original frontier list. Bind a
            # newly available cover only to nodes using the projection.
            refs = selected_proper_frontiers(mask,only=(s,c))
            available = proper_frontier_data(ARCHIVES,refs)
            choice = choose_cover(available)
            if choice is None:
                candidates = available.get((s,c),())
                require(candidates,"no proved fragment cover for this projection")
                index = max(range(len(candidates)),key=lambda j:(candidates[j][0],-len(candidates[j][1])))
                choice = len(candidates[index][1]),index
            tree["projection_fragment_ref"] = refs[choice[1]]
            index = 0
        else:
            index = choice[1]
        tree["paired_fragment_projection"] = [s,c,index]
    if paired_energies:
        tree["paired_energy_premise"] = True
    contact_frontiers = fragment_frontier_counts(proper_sources)
    if energy_partition and "energy_partition" not in tree:
        if (5,0) not in proper_sources:
            print(f"no all-strong proper five-point cover for {mask}",flush=True)
            return
        cover_cap = max(cap for cap,_,_ in proper_sources[5,0])
        level = cover_cap if energy_level is None else energy_level
        require(level<=cover_cap,"requested parent energy threshold exceeds its fragment cover")
        tree["energy_partition"] = [5,0,str(level)]
    if six_maximum and "strong_six_maximum" not in tree:
        candidates = [keep for _,code,keep in induced(N,mask,(6,)) if code==0]
        if not candidates:
            print(f"no all-strong six-point subset for {mask}",flush=True)
            return
        tree["strong_six_maximum"] = list(candidates[0])
    if six_energy is not None and "strong_six_energy" not in tree:
        require((6,0) in proper_sources and any(cap>=six_energy for cap,_,_ in proper_sources[6,0]),
                "six-point energy split exceeds its verified fragment cover")
        tree["strong_six_energy"] = str(six_energy)
    if inherit and "root_budget" not in tree:
        tree["root_budget"] = best_moment_root(mask)
        require(tree["root_budget"] is not None,"missing root moment budget")
    if strong_maximum is not None:
        tree["strong_maximum_cut"] = str(strong_maximum)
    if outer_shell is not None:
        tree["outer_shell_cut"] = str(outer_shell)
    if star_shell is not None and "star_shell" not in tree:
        pairs = census.edges(N)
        choices = []
        for _,code,kept in induced(N,mask,(N-1,)):
            vertex = next(i for i in range(N) if all(i not in pairs[e] for e in kept))
            floor = bounds[N-1,code]
            if floor is not None:
                choices.append((fragment_ceiling(mask,code,kept)-floor,vertex))
        require(choices,"incident shell lacks a proper fragment bound")
        tree["star_shell"] = [min(choices)[1],str(star_shell)]
    if mean_bins and "mean_partition" not in tree:
        hint = tree.get("root_budget",{}).get("dual",{}).get("suggested_split",[-1])[0]
        orbit = max(ColoredMoments(N,mask).edge_orbits(),key=lambda o:(len(o)>1,hint in o,len(o)))
        tree["mean_partition"] = [orbit[0],mean_bins]
    if shell_cut is not None and "shell_partition" not in tree:
        hint = tree.get("root_budget",{}).get("dual",{}).get("suggested_split",[-1])[0]
        orbits = [o for o in ColoredMoments(N,mask).edge_orbits() if (mask>>o[0]&1)==int(shell_kind=="weak")]
        selected = []
        for orbit in sorted(orbits,key=lambda o:(hint not in o,-len(o),o)):
            if len(orbit)+len(selected)<=4:
                selected.extend(orbit)
        if not selected:
            print(f"no invariant set of four or fewer {shell_kind} edges for {mask}",flush=True)
            return
        tree["shell_partition"] = [sorted(selected),str(shell_cut)]
        tree["shell_kind"] = shell_kind
    if (marked_pair or height_partition) and "marked_face" not in tree:
        hint = tree.get("root_budget",{}).get("dual",{}).get("suggested_split",[-1])[0]
        if height_partition:
            faces = [(f,tuple(face_guests(mask,f))) for f in combinations(range(N),3)]
            mark = max(faces,key=lambda v:len(v[1]))
            if len(mark[1])<2:
                return
            tree["height_partition"] = True
            if normal_volume_forces:
                mark = mark[0],tuple(v for v in range(N) if v not in mark[0])
                tree["all_heights"] = True
        else:
            mark = select_marked_pair(mask,hint)
        if mark is None:
            return
        face,guests = mark
        types = {mask>>census.edges(N).index(p)&1 for p in combinations(guests,2)}
        sources = {}
        for p in CHECKPOINTS.glob("face5_*.json.gz"):
            r = read_json(p)
            if r["weak"] not in types:
                continue
            key = r["weak"],r["sign"],r["mode"]
            if key not in sources or F(r["lower"])>F(sources[key]["lower"]):
                sources[key] = r
        tree.update(marked_face=[list(face),list(guests)],marked_fragments=list(sources.values()))
    if ordered_axes and "ordered_axes" not in tree:
        axes = []
        hint = tree.get("root_budget",{}).get("dual",{}).get("suggested_split",[-1])[0]
        for _ in range(ordered_axes):
            choices = [o for o in ColoredMoments(N,mask,fixed=axes).edge_orbits() if len(o)>1]
            if not choices:
                break
            best = max(choices,key=lambda o:(hint in o,mask>>o[0]&1,len(o)))
            axes.append(hint if hint in best else best[0])
        tree["ordered_axes"] = axes
    geometry = {} if tree.get("geometric_budget") is True else None
    prior = root_marginal_budget(inst,mask,short_cut,tree["root_budget"],construction=True,geometry=geometry) if "root_budget" in tree else None
    if penalty_orbits and "penalty_axes" not in tree:
        require(prior is not None,"penalty split requires inherited marginals")
        hint = tree["root_budget"]["dual"].get("suggested_split",[-1])[0]
        choices = sorted(ColoredMoments(N,mask).edge_orbits(),key=lambda o:(hint not in o,-len(o),-(mask>>o[0]&1)))
        tree["penalty_axes"] = [o[0] for o in choices[:penalty_orbits]]
        tree["penalty_divisor"] = penalty_divisor
    nodes = tree["nodes"]
    recovered = tree.get("recovered_leaves",{})
    checked = set(tree.get("checked_split_duals",()))
    covered = set()
    for i in sorted(map(int,nodes),reverse=True):
        if str(i) in recovered or "split" not in nodes[str(i)] or (2*i+1 in covered and 2*i+2 in covered):
            covered.add(i)
    raw = symmetric_support(inst,mask,short_cut)
    projection_sources = projection_frontier_data(ARCHIVES,tree,proper_sources)
    pair_images = (paired_fragment_images(mask,raw,prior,tree["paired_fragment_projection"],projection_sources)
                   if "paired_fragment_projection" in tree else None)
    joint_costs = None
    if tree.get("paired_energy_premise") is True:
        s,c,index = tree["paired_fragment_projection"]
        joint_costs = embedded_cover_domains(mask,raw,prior,(s,c),index,projection_sources,cost_cases=True,allow_above_cap=True)
    mark_root = tree_mark(mask,tree)
    values = {(r["weak"],r["sign"],r["mode"]):F(r["lower"]) for r in tree.get("marked_fragments",[])}
    pending = deque((*entry,intersection_geometry(tree,entry[0],geometry)) for entry in budget_tree_domains(mask,raw,tree,prior,proper_sources))
    roots = [entry[0] for entry in pending]
    root_boxes = {entry[0]:entry[1] for entry in pending} if joint_frontier else {}
    if joint_frontier:
        print(f"combined frontier {mask} root cells={len(roots)}",flush=True)
    if diameter_bins:
        print(f"diameter cover {mask} root cells={len(pending)}",flush=True)
    if penalty_orbits:
        print(f"marginal penalty cover {mask} cells={len(pending)}",flush=True)
    if height_partition:
        print(f"height partition {mask} anchor={mark_root[0]} guests={mark_root[1]} cells={len(pending)}",flush=True)
    if outer_shell is not None:
        print(f"physical shell census {mask} cut={outer_shell} surviving orbit cases={len(pending)}",flush=True)
    if star_shell is not None:
        print(f"incident shell {mask} vertex={tree['star_shell'][0]} cut={star_shell} root cells={len(pending)}",flush=True)
    if six_maximum:
        print(f"six-point diameter cover {mask} root cells={len(pending)}",flush=True)
    if embedded_cover is not None:
        print(f"overlapping embedded fragment cover {mask} root cells={len(pending)}",flush=True)
    if energy_partition:
        print(f"shared-triangle fragment energy cover {mask} root cells={len(pending)}",flush=True)
    if scan_frame_groups:
        require(joint_frontier and 2<=scan_frame_groups<=16,"enclosing frame scan needs two to sixteen combined roots")
        deadline = monotonic()+wall
        certificates = tree.setdefault("enclosing_frames",[])
        closed = 0
        for members,hull in partition_nearby_roots(pending,covered,scan_frame_groups):
            if stopping() or monotonic()>=deadline:
                break
            g,box = enclosing_frame_support(inst,mask,hull,short_cut,bounds,prior)
            rows = None
            if box is not None:
                box,rows = cell_coordinate_bounds(g,inst,box,short_cut,max(1,cell_coordinates),coordinate_seconds,-1,True)
            packet = {"box":[[str(a),str(b)] for a,b in hull],"extent":rows}
            if box is not None and group_moments and all(a<b for a,b in colored_support(box)):
                graph = enclosing_moment_graph(mask,tree,members,box,geometry)
                graph.fragment_bounds,graph.fragment_profiles = bounds,profile_map
                graph.maximum_covers,graph.prior_budget = max_covers,prior
                graph.frontier_contacts = contact_frontiers
                graph.five_frontiers = proper_sources.get((5,0),())
                graph.six_frontiers = proper_sources.get((6,0),())
                graph.gradient_short_cut,graph.use_fragment_gradients = short_cut,fragment_gradients
                graph.weighted_rank = weighted_rank
                if cell_fragments:
                    packet.update(members=members,refined_fragments=True)
                    box = enclosing_fragment_domain(graph,inst,box,short_cut,fragment_costs,bin_sources,proper_sources)
                    if box is not None and pair_images is not None:
                        clipped,comparisons = paired_fragment_projection(graph,box,pair_images)
                        if clipped!=box or comparisons!=graph.order:
                            packet["projected_fragments"] = True
                            box,graph.order = clipped,comparisons
                    if box is None:
                        packet.update(dual=None,lower=None)
                proof = None if box is None else graph.construct_colored_moment(inst,box,seconds=seconds,compact=True,localize=True,
                                                       forces=forces,geometric_splits=geometric_splits,
                                                       clique_minors=clique_minors,stretch_counts=stretch_counts,
                                                       rank_distances=rank_distances,sparse_box_cuts=sparse_box_cuts,
                                                       sparse_sextic=sparse_sextic)
                if proof is not None:
                    floor = graph.colored_floor(inst,box,proof)
                    print(f"enclosing moment {mask} roots={members} exact_floor={float(floor):.9f}",flush=True)
                    if floor>inst.U:
                        packet.update(members=members,dual=proof,lower=str(floor))
                        box = None
            if box is None:
                index = len(certificates)
                certificates.append(packet)
                for i in members:
                    key = str(i)
                    if key in nodes:
                        recovered[key] = {"enclosing_frame":index}
                        tree["recovered_leaves"] = recovered
                    else:
                        nodes[key] = {"enclosing_frame":index}
                    covered.add(i)
                closed += len(members)
                checkpoint()
            print(f"enclosing frame {mask} roots={members} excluded={box is None}",flush=True)
        total,missing = colored_frontier_counts(tree,roots)
        print(f"enclosing frame scan {mask} new={closed} closed={total}/{len(roots)} open_cells={missing}",flush=True)
        if not missing:
            publish_exclusion_json(mask,"symmetric_tree",packed_colored_tree(tree,roots))
        return
    if scan_shell_ranks or scan_shell_bundles:
        require(outer_shell is not None or joint_frontier or star_shell is not None or six_maximum or embedded_cover is not None,"rank scans require a verified root cover")
        field = "scanned_bundle_roots" if scan_shell_bundles else "scanned_rank_roots"
        scanned = set(tree.get(field,()))
        stop = monotonic()+wall
        added = 0
        for i,cell,fixed,order,sign,root_prior,root_geometry in pending:
            key = str(i)
            if i in covered or key in scanned:
                continue
            if stopping() or monotonic()>=stop:
                break
            leaf = None
            if scan_shell_bundles:
                graph = ColoredMoments(N,mask,fixed=fixed)
                graph.order,graph.prior_budget = order,root_prior
                graph.geometry_budget = root_geometry
                graph.fragment_bounds,graph.fragment_profiles = bounds,profile_map
                graph.maximum_covers = max_covers
                graph.frontier_contacts = contact_frontiers
                graph.five_frontiers = proper_sources.get((5,0),())
                graph.six_frontiers = proper_sources.get((6,0),())
                graph.gradient_short_cut,graph.use_fragment_gradients = short_cut,fragment_gradients
                graph.transport_forces = transport_forces
                graph.weighted_rank = weighted_rank
                graph.scaled_fragments = scaled_fragments
                receipt,bound = graph.radial_rank_envelope(inst,cell,seconds)
                if bound is not None and bound>inst.U:
                    leaf = {"raw_radial_dual":receipt,"lower":str(bound)}
            else:
                cut,t,h,estimate = energy_rank_reference(N,colored_support(cell))
                if cut is not None and estimate>float(inst.U)-.003:
                    _,centers,brackets = cut
                    receipt = [centers,brackets,round(t*4096),round(h*4096)]
                    bound = shell_rank_scalar_floor(inst,cell,receipt)
                    if bound>inst.U:
                        leaf = {"shell_rank":receipt,"lower":str(bound)}
            if leaf is not None:
                if key in nodes:
                    recovered[key] = leaf
                    tree["recovered_leaves"] = recovered
                else:
                    nodes[key] = leaf
                covered.add(i)
                added += 1
            scanned.add(key)
            if len(scanned)%8==0:
                tree[field] = sorted(scanned)
                checkpoint()
        tree[field] = sorted(scanned)
        checkpoint()
        complete,missing = colored_frontier_counts(tree,roots)
        print(f"shell scan {mask} new={added} closed={complete}/{len(roots)} open_cells={missing}",flush=True)
        if not missing:
            publish_exclusion_json(mask,"symmetric_tree",packed_colored_tree(tree,roots))
        return
    breadth_first = bool(breadth or diameter_bins or mark_root is not None or penalty_orbits or mean_bins or
                         shell_cut is not None or strong_maximum is not None or outer_shell is not None or star_shell is not None)
    priorities,ranked = {},[]
    radial_child_directions = {}
    def best_descendant(i,floor):
        if i in covered:
            return -float("inf")
        row = nodes.get(str(i),{})
        if "split" in row:
            for name in ("child_budget","secondary_budget"):
                if name in row:
                    floor = max(floor,float(F(row[name]["lower"])))
            floor = max(best_descendant(2*i+1,floor),best_descendant(2*i+2,floor))
        priorities[i] = floor
        return floor
    def push_ranked(entry):
        i,cell,*_,budget,_geometry = entry
        if i in covered:
            return
        score = priorities.get(i,-float("inf"))
        if budget is not None:
            floor = inst.U-budget[0]+F(sum(budget_minimum(row,*band) for row,band in zip(budget[1],cell,strict=True)),BUDGET_UNIT)
            score = max(score,float(floor))
        heapq.heappush(ranked,(-score,i,entry))
    if near_first:
        for entry in pending:
            best_descendant(entry[0],float(inst.U-entry[-2][0]) if entry[-2] is not None else -comb(N,2))
            push_ranked(entry)
    deadline = monotonic()+wall
    added = 0
    missing = 0
    queue = ranked if near_first else pending
    while queue:
        if stopping():
            return
        if near_first:
            entry = heapq.heappop(ranked)[2]
        else:
            entry = pending.popleft() if breadth_first else pending.pop()
        i,raw,fixed,order,sign,prior,geometry = entry
        mark = case_mark(mark_root,sign,tree)
        key = str(i)
        if i in covered:
            # Fully recorded subtrees have no open descendants to construct.
            # The standalone verifier still replays every archived receipt.
            continue
        if roots_only and i not in roots:
            missing += 1
            continue
        support = tree_cell_support(inst,mask,raw,fixed,short_cut,bounds,mark,sign,prior,tree)
        if support is not None and order:
            support = loc._clip_order(support,order)
        contracted = nodes.get(key,{}).get("geometric_contraction",False)
        if support is not None and (contracted or key not in nodes and contract_geometry):
            narrowed = contract_geometric_budgets(support,geometry,order)
            use_joint = contracted=="joint_radial" or key not in nodes
            joint = joint_radial_support(narrowed,geometry,order) if use_joint else narrowed
            contracted = "joint_radial" if joint!=narrowed else narrowed!=support
            narrowed = joint
            if contracted and key not in nodes:
                changed = "empty" if narrowed is None else str(sum(a!=b for a,b in zip(support,narrowed,strict=True)))
                print(f"geometric contraction {mask} node={i} changed_edges={changed}",flush=True)
            support = narrowed
        graph = ColoredMoments(inst.n,mask,fixed=fixed)
        graph.probe_orbit_splits = maximum and geometric_splits
        graph.radial_gram_directions = radial_child_directions.pop(i,())
        graph.fragment_bounds = bounds
        graph.fragment_profiles = profile_map
        graph.maximum_covers = max_covers
        graph.frontier_contacts = contact_frontiers
        graph.five_frontiers = proper_sources.get((5,0),())
        graph.six_frontiers = proper_sources.get((6,0),())
        graph.gradient_short_cut,graph.use_fragment_gradients = short_cut,fragment_gradients
        graph.transport_forces = transport_forces
        graph.weighted_rank = weighted_rank
        graph.scaled_fragments = scaled_fragments
        graph.prior_budget = prior
        graph.geometry_budget = geometry
        graph.order = order
        set_tree_mark(graph,mark,sign,values)
        cover_contracted = nodes.get(key,{}).get("maximum_contraction",False)
        if support is not None and (cover_contracted or key not in nodes and max_covers and cell_fragments):
            use_overlap = key not in nodes or cover_contracted in ("overlap","packed_overlap")
            packed = key not in nodes or cover_contracted=="packed_overlap"
            narrowed = maximum_fragment_support(inst,mask,support,max_covers,bounds if use_overlap else None,packing=packed)
            cover_contracted = narrowed!=support and ("packed_overlap" if packed else "overlap" if use_overlap else True)
            if cover_contracted and key not in nodes:
                changed = "empty" if narrowed is None else str(sum(a!=b for a,b in zip(support,narrowed,strict=True)))
                print(f"fragment maximum contraction {mask} node={i} changed_edges={changed}",flush=True)
            support = narrowed
        local_costs = nodes.get(key,{}).get("local_fragment_costs",False)
        if support is not None and (local_costs or key not in nodes and cell_fragments):
            use_bins = bool(bin_sources) and bin_costs if key not in nodes else local_costs=="maximum_radial"
            use_max = bool(max_covers) if key not in nodes else local_costs in ("maximum","maximum_radial")
            support = local_fragment_support(graph,inst,support,short_cut,fragment_costs,max_covers if use_max else None,
                                             bin_sources if use_bins else None)
            local_costs = bool(graph.local_fragment_floors) and ("maximum_radial" if use_bins else "maximum" if use_max else True)
            if local_costs and key not in nodes:
                print(f"cell fragments {mask} node={i} improved_subsets={len(graph.local_fragment_floors)}",flush=True)
        proper_costs = nodes.get(key,{}).get("proper_fragment_costs",False)
        if support is not None and (proper_costs or key not in nodes and fragment_tree_costs and proper_sources):
            support,proper_costs = proper_frontier_support(graph,inst,support,short_cut,proper_sources)
            if proper_costs and key not in nodes:
                print(f"embedded fragment frontier tightened {mask} node={i}",flush=True)
        domain_clip = nodes.get(key,{}).get("proper_fragment_domains",False)
        if support is not None and (domain_clip or key not in nodes and fragment_tree_costs and proper_sources):
            ordered_domains = domain_clip=="ordered" or key not in nodes and bool(graph.order)
            narrowed = proper_frontier_domains(graph,inst,support,short_cut,proper_sources,ordered=ordered_domains)
            domain_clip = narrowed!=support and ("ordered" if ordered_domains else True)
            if domain_clip and key not in nodes:
                print(f"embedded fragment distance cover tightened {mask} node={i}",flush=True)
            support = narrowed
        signed_cones = nodes.get(key,{}).get("signed_force_cones",False)
        if support is not None and (signed_cones or key not in nodes and (weighted_rank or transport_forces or star_shell is not None)):
            narrowed = signed_force_support(graph,inst,support,short_cut)
            signed_cones = narrowed!=support
            if signed_cones and key not in nodes:
                print(f"signed force hull tightened {mask} node={i}",flush=True)
            support = narrowed
        if support is not None and "energy_partition" in tree:
            size,code,cap = tree["energy_partition"]
            support = proper_energy_support(graph,inst,support,short_cut,(size,code),F(cap),sign["fragment_energy"],proper_sources)
        if support is not None and "strong_six_energy" in tree:
            core = (tuple(tree["strong_six_maximum"]),)
            sides = (core,()) if sign["six_high"] else ((),core)
            support = proper_energy_support(graph,inst,support,short_cut,(6,0),F(tree["strong_six_energy"]),sides,proper_sources,ordered=True)
        five_extents = nodes.get(key,{}).get("five_distances")
        if support is not None and (five_extents is not None or key not in nodes and weighted_rank):
            support,five_extents = five_distance_extents(graph,inst,support,short_cut,five_extents)
            if five_extents and key not in nodes:
                print(f"five-point geometry {mask} node={i} cuts={len(five_extents)}",flush=True)
        paired = nodes.get(key,{}).get("paired_fragment_projection",False)
        if support is not None and (paired or key not in nodes and pair_images is not None):
            narrowed,comparisons = paired_fragment_projection(graph,support,pair_images)
            paired = narrowed!=support or comparisons!=order
            if paired and key not in nodes:
                print(f"paired fragment projection {mask} node={i} empty={narrowed is None} extra_orders={len(comparisons)-len(order)}",flush=True)
            support,graph.order,order = narrowed,comparisons,comparisons
        paired_costs = nodes.get(key,{}).get("paired_fragment_energy_costs",False)
        if support is not None and (paired_costs or key not in nodes and paired_energies):
            cell_budgets = paired_costs=="cell_budgets" or key not in nodes and len(joint_costs)<=256
            support,improved = apply_paired_energy(graph,inst,support,short_cut,tuple(tree["paired_fragment_projection"][:2]),joint_costs,
                                                   cell_budgets=cell_budgets)
            paired_costs = improved and ("cell_budgets" if cell_budgets else True)
            if paired_costs and key not in nodes:
                print(f"coupled subcluster energy {mask} node={i} empty={support is None}",flush=True)
        if signed_trilateration:
            graph.split_edges = {e for e,pair in enumerate(census.edges(N)) if any(v in mark[0] for v in pair)}
        if key in nodes and "cell_coordinates" in nodes[key]:
            support = stationary_extent_box(graph,inst,support,short_cut,bounds,nodes[key]["cell_coordinates"],construction=True)
        bands = None
        if key in nodes and budget_bands:
            support,bands = budget_domains(support,prior)
        old_support,old_bands = support,bands
        if key in nodes and "cell_marginal" in nodes[key]:
            support,bands = local_marginal_domain(graph,inst,support,nodes[key]["cell_marginal"],bands,
                                                  radon=nodes[key].get("marginal_radon") is True)
        if rebalance and key in nodes and key not in checked:
            row = nodes[key]
            receipts = []
            if "child_budget" in row or "secondary_budget" in row:
                source = row.get("child_budget") or row["secondary_budget"]
                receipts.append((support,bands,source["dual"],F(source["lower"]),True))
            if "cell_marginal" in row:
                proof = row["cell_marginal"]
                receipts.append((old_support,old_bands,proof,graph.colored_floor(inst,old_support,proof,bands=old_bands),False))
            for domain,active,source,floor,after_marginal in receipts:
                if inst.U-floor>F(1,4):
                    continue
                proof,value = rebalance_moment_dual(graph,inst,domain,source,floor,active)
                print(f"stored cell {mask} node={i} original={float(floor):.9f} recovered={float(value):.9f}",flush=True)
                if value>inst.U:
                    leaf = {"dual":proof,"lower":str(value)}
                    if contracted:
                        leaf["geometric_contraction"] = contracted
                    if cover_contracted:
                        leaf["maximum_contraction"] = cover_contracted
                    if local_costs:
                        leaf["local_fragment_costs"] = local_costs
                    if proper_costs:
                        leaf["proper_fragment_costs"] = True
                    if domain_clip:
                        leaf["proper_fragment_domains"] = domain_clip
                    if signed_cones:
                        leaf["signed_force_cones"] = True
                    if five_extents:
                        leaf["five_distances"] = five_extents
                    if paired:
                        leaf["paired_fragment_projection"] = True
                    if paired_costs:
                        leaf["paired_fragment_energy_costs"] = paired_costs
                    if "cell_coordinates" in row:
                        leaf["cell_coordinates"] = row["cell_coordinates"]
                    if after_marginal and "cell_marginal" in row:
                        leaf["cell_marginal"] = row["cell_marginal"]
                    recovered[key] = leaf
                    tree["recovered_leaves"] = recovered
                    covered.add(i)
                    checkpoint()
                    break
            if receipts:
                checked.add(key)
                tree["checked_split_duals"] = sorted(checked)
            if i in covered:
                continue
        def solve_cell(box,bands=None,refined=False):
            radial = value = None
            if rank_only or rank_envelope and not refined:
                radial,value = graph.radial_rank_envelope(inst,box,seconds,bands)
                if rank_only or value is not None and value>inst.U:
                    return radial
                if radial is not None:
                    ranked = sorted((b for b in radial["squares"] if b["kind"]=="rank_distance_local"),
                                    key=lambda b:b["factors"][0][0],reverse=True)
                    graph.rank_seeds = [b["cut"] for b in ranked[:12]]
            options = dict(seconds=seconds,compact=True,localize=True,forces=forces or refined,
                sparse_sextic=sparse_sextic,extended=sparse_sextic,
                covariance=covariance or refined,angular=angular,exterior=exterior,contacts=contacts,spectral=spectral,
                planes=planes,bands=bands,energy_tensors=energy_tensors or refined,
                virial_localizers=virial_localizers or refined,geometric_splits=geometric_splits,dense_grid=refined,
                sparse_box_cuts=sparse_box_cuts and not refined,normal_volume_forces=normal_volume_forces,
                clique_minors=clique_minors,mixed_minors=mixed_minors,stretch_counts=stretch_counts,joint_radial=joint_radial,
                rank_distances=rank_distances or rank_envelope)
            try:
                proof = graph.construct_colored_moment(inst,box,**options)
            except MemoryError:
                if not sparse_sextic:
                    raise
                print(f"degree-six proposal exceeded the address-space limit for {mask} node={i}; resuming degree four",flush=True)
                options.update(sparse_sextic=False,extended=False)
                proof = graph.construct_colored_moment(inst,box,**options)
            bound = None
            ray_retry = proof is not None and graph.last_proposal_farkas and (polish_splits or joint_frontier or sparse_sextic)
            # An ill-conditioned infeasibility ray can also be returned at the
            # time limit as a large finite objective. Compare exact floors first.
            finite_retry = proof is not None and sparse_sextic and radial is not None and graph.last_proposal_above_cutoff
            if ray_retry or finite_retry:
                bound = graph.colored_floor(inst,box,proof,bands=bands)
                if bound<=inst.U and (ray_retry or bound < value):
                    other = graph.construct_colored_moment(inst,box,elastic=True,**options)
                    if other is not None:
                        other_floor = graph.colored_floor(inst,box,other,bands=bands)
                        print(f"elastic proposal {mask} node={i} ray={float(bound):.8f} exact_floor={float(other_floor):.8f}",flush=True)
                        if other_floor>bound:
                            proof,bound = other,other_floor
            if graph.geometry_budget is not None and (proof is None or bound is not None and bound<inst.U-1):
                hint = proof.get("suggested_split") if proof is not None else None
                for index,ancestor in enumerate((graph.geometry_budget,*graph.geometry_budget.get("ancestors",()))):
                    if "energy_floor" not in ancestor:
                        continue
                    basic = radial_budget_certificate(graph,index)
                    basic_floor = graph.colored_floor(inst,box,basic,bands=bands)
                    if bound is None or basic_floor>bound:
                        if hint:
                            basic["suggested_split"] = hint
                        proof,bound = basic,basic_floor
            if radial is not None:
                if proof is None:
                    return radial
                if bound is None:
                    bound = graph.colored_floor(inst,box,proof,bands=bands)
                near_numerical = (sparse_sextic and proof["degree"]==6 and getattr(graph,"last_proposal_above_cutoff",False)
                                  and 0<=inst.U-bound<=F(1,8))
                if proof["degree"]==6 and (rebalance and value>bound or near_numerical):
                    # Rounding can leave a large polynomial residual in a sextic dual.
                    previous = bound
                    proof,bound = rebalance_moment_dual(graph,inst,box,proof,bound,bands)
                    if bound>previous:
                        print(f"rebalanced sextic {mask} node={i} before={float(previous):.9f} after={float(bound):.9f}",flush=True)
                if (sparse_sextic and proof["degree"]==6 and abs(bound-value)<=F(1,12)
                        and 0<=inst.U-max(bound,value)<=F(1,32)):
                    combined = graph.combined_energy_floor(inst,box,proof,radial,bands)
                    print(f"combined energy {mask} node={i} radial={float(value):.9f} moment={float(bound):.9f} joint={float(combined):.9f}",flush=True)
                    if combined>inst.U:
                        return dict(proof,companion_radial_dual=radial)
                if value>bound:
                    print(f"retained radial dual {mask} node={i} radial={float(value):.9f} moment={float(bound):.9f}",flush=True)
                    if geometric_splits and proof.get("suggested_split") and not getattr(graph,"last_proposal_farkas",False):
                        # Keep the rigorous radial bound and the split that
                        # was proposed using the moment covariance.
                        return dict(radial,suggested_split=proof["suggested_split"])
                    return radial
            return proof
        def polish_bound(proof,floor,bands):
            near = polish_splits and nearby_refinement is not None and floor is not None and inst.U-floor<=nearby_refinement
            if floor is not None and floor<=inst.U and (rebalance or near):
                return rebalance_moment_dual(graph,inst,support,proof,floor,bands)
            return proof,floor
        root_trials = "polished_bin_roots" if bin_costs else "polished_maximum_roots" if max_covers else "polished_shell_roots"
        shell_root = i in roots and (roots_only or resume_radial and key not in tree.get(root_trials,()))
        if ((polish_splits or roots_only) and key in nodes and "split" in nodes[key] and
                (shell_root or any(str(j) not in nodes for j in (2*i+1,2*i+2)) or
                 "child_budget" in nodes[key] and nearby_refinement is not None and
                 inst.U-F(nodes[key]["child_budget"]["lower"])<=2*nearby_refinement)):
            if added>=budget or monotonic()>=deadline or stopping():
                return
            old_graph,base_support = graph,support
            flags = {k:v for k,v in nodes[key].items() if k in
                     ("cell_coordinates","cell_marginal","geometric_contraction","maximum_contraction","local_fragment_costs","proper_fragment_costs","proper_fragment_domains","signed_force_cones","five_distances","paired_fragment_projection","paired_fragment_energy_costs")}
            if ("energy_partition" not in tree and "strong_six_energy" not in tree and not tree.get("budget_bands") and
                    not ({"cell_marginal","cell_coordinates","maximum_contraction","local_fragment_costs",
                          "proper_fragment_costs","proper_fragment_domains","signed_force_cones","five_distances","paired_fragment_projection","paired_fragment_energy_costs"} & flags.keys())):
                if contract_geometry and not contracted:
                    support = contract_geometric_budgets(support,geometry,order)
                    if support!=base_support:
                        flags["geometric_contraction"] = True
                if cell_fragments and max_covers and support is not None and not cover_contracted:
                    narrowed = maximum_fragment_support(inst,mask,support,max_covers,bounds,packing=True)
                    if narrowed!=support:
                        flags["maximum_contraction"] = "packed_overlap"
                    support = narrowed
                if cell_fragments and support is not None:
                    graph = copy(graph)
                    graph.local_fragment_floors = {}
                    support = local_fragment_support(graph,inst,support,short_cut,fragment_costs,max_covers,bin_sources if bin_costs else None)
                    if graph.local_fragment_floors:
                        flags["local_fragment_costs"] = "maximum_radial" if bin_costs and bin_sources else "maximum" if max_covers else True
            added += 1
            if support is None:
                recovered[key] = dict(flags,empty=True)
                tree["recovered_leaves"] = recovered
                covered.add(i)
                checkpoint()
                continue
            proof = solve_cell(support,bands)
            if proof is not None:
                floor = graph.colored_floor(inst,support,proof,bands=bands)
                proof,floor = polish_bound(proof,floor,bands)
                if not rank_only and nearby_refinement is not None and 0<=inst.U-floor<=nearby_refinement:
                    stronger = solve_cell(support,bands,True)
                    if stronger is not None:
                        candidate = graph.colored_floor(inst,support,stronger,bands=bands)
                        stronger,candidate = polish_bound(stronger,candidate,bands)
                        if candidate>floor:
                            proof,floor = stronger,candidate
                print(f"reoptimized split {mask} node={i} exact_floor={float(floor):.9f}",flush=True)
                if floor>inst.U:
                    recovered[key] = dict(flags,dual=proof,lower=str(floor))
                    tree["recovered_leaves"] = recovered
                    covered.add(i)
                    checkpoint()
                    continue
            if shell_root and key not in tree.get(root_trials,()):
                tree.setdefault(root_trials,[]).append(key)
                checkpoint()
            graph,support = old_graph,base_support
        if key not in nodes:
            if repair_only:
                missing += 1
                continue
            if added>=budget or monotonic()>=deadline or stopping():
                complete,open_cells = colored_frontier_counts(tree,roots)
                print(f"compact tree {mask}: {len(nodes)} records, {complete}/{len(roots)} root cases closed, "
                      f"{open_cells} open cells",flush=True)
                return
            coordinate_proof = None
            if support is not None and cell_coordinates:
                hint = tree.get("root_budget",{}).get("dual",{}).get("suggested_split",[-1])[0]
                narrowed,rows = cell_coordinate_bounds(graph,inst,support,short_cut,cell_coordinates,coordinate_seconds,hint,frame_extents)
                if narrowed!=support:
                    support,coordinate_proof = narrowed,rows
            if budget_bands:
                support,bands = budget_domains(support,prior)
            floor = None
            if support is None:
                row = {"empty":True}
            else:
                proof = None
                preliminary = False
                neighbor = str(i-1 if i%2==0 else i+1)
                sibling = recovered.get(neighbor,nodes.get(neighbor,{})).get("dual")
                if sibling is not None and "companion_radial_dual" in sibling:
                    sibling = None
                if joint_frontier and i in root_boxes:
                    group_count = len(graph.edge_orbits())
                    candidate_roots = []
                    for other,source_box in root_boxes.items():
                        record = recovered.get(str(other),nodes.get(str(other),{}))
                        template = record.get("dual")
                        if template is None or "companion_radial_dual" in template or len(template["marginals"])!=group_count:
                            continue
                        difference = sum(abs(float(a-l))+abs(float(b-h)) for (a,b),(l,h)
                                         in zip(root_boxes[i],source_box,strict=True))
                        candidate_roots.append((difference,other,template))
                    for _,other,template in sorted(candidate_roots)[:2]:
                        trial = dict(template)
                        trial.pop("ancestor_multipliers",None)
                        trial.pop("suggested_split",None)
                        try:
                            value = graph.colored_floor(inst,support,trial,bands=bands)
                        except (ValueError,KeyError,IndexError):
                            continue
                        if value>inst.U:
                            proof,floor = trial,value
                            print(f"transferred strict root {mask} node={i} from={other} exact_floor={float(value):.9f}",flush=True)
                            break
                if proof is None and joint_frontier and cell_marginals and i in roots:
                    # A nearby root often needed one marginal contraction before
                    # its final proof. Try that wider-box dual on this root.
                    candidates = sorted((k for k in roots if str(k) in nodes and "cell_marginal" in nodes[str(k)]),
                                        key=lambda k:(abs(k-i),k))
                    if candidates:
                        other = str(candidates[0])
                        trial = dict(nodes[other]["cell_marginal"])
                        trial.pop("ancestor_multipliers",None)
                        trial.pop("suggested_split",None)
                        if len(trial["marginals"])==len(graph.edge_orbits()):
                            try:
                                value = graph.colored_floor(inst,support,trial,bands=bands)
                            except (ValueError,KeyError,IndexError):
                                value = None
                            if value is not None and value>inst.U-(F(1,10) if marginal_gap is None else marginal_gap):
                                proof,floor = trial,value
                                preliminary = value<=inst.U
                                print(f"transferred root {mask} node={i} from={other} exact_floor={float(value):.9f}",flush=True)
                if proof is None and (polish_splits or cell_rays) and sibling is not None and len(sibling["marginals"])==len(graph.edge_orbits()):
                    # Multipliers are proposals on a different box. Accept only
                    # a strict bound recalculated on this cell's own premises.
                    trial = dict(sibling)
                    trial.pop("ancestor_multipliers",None)
                    try:
                        value = graph.colored_floor(inst,support,trial,bands=bands)
                    except ValueError:
                        value = None  # e.g. the two children have different order or gamma rows
                    if value is not None and value>inst.U:
                        proof,floor = trial,value
                        print(f"transferred cell {mask} node={i} from={neighbor} exact_floor={float(value):.9f}",flush=True)
                if cell_rays and proof is None:
                    template = sibling or tree.get("root_budget",{}).get("dual")
                    if template is not None and template["degree"]==4:
                        trial = graph.construct_colored_moment(inst,support,seconds=seconds,template=template,
                            compact=True,sparse_template=True,localize=True,forces=forces,sparse_box_cuts=sparse_box_cuts,bands=bands)
                        if trial is not None and graph.colored_floor(inst,support,trial,bands=bands)>inst.U:
                            proof = trial
                if proof is None:
                    proof = solve_cell(support,bands)
                if floor is None and proof is not None:
                    floor = graph.colored_floor(inst,support,proof,bands=bands)
                premise = None
                radon_closed = False
                active_bands = bands
                if (cell_marginals and floor is not None and floor<=inst.U
                        and (marginal_gap is None or inst.U-floor<=marginal_gap)):
                    try_radon = sparse_sextic and inst.U-floor<=F(1,8)
                    narrowed,bands = local_marginal_domain(graph,inst,support,proof,active_bands,radon=try_radon)
                    radon_closed = try_radon and narrowed is None
                    if narrowed!=support or (bands!=active_bands and any(len(v)>1 for v in bands)):
                        premise,support = proof,narrowed
                        active_bands = bands
                        proof = solve_cell(support,bands) if support is not None else None
                        floor = graph.colored_floor(inst,support,proof,bands=bands) if proof is not None else None
                if preliminary and premise is None:
                    alternative = solve_cell(support,active_bands)
                    value = graph.colored_floor(inst,support,alternative,bands=active_bands) if alternative is not None else None
                    if value is not None and value>floor:
                        proof,floor = alternative,value
                proof,floor = polish_bound(proof,floor,active_bands)
                if not rank_only and nearby_refinement is not None and floor is not None and 0<=inst.U-floor<=nearby_refinement:
                    stronger = solve_cell(support,active_bands,True)
                    if stronger is not None:
                        candidate = graph.colored_floor(inst,support,stronger,bands=active_bands)
                        stronger,candidate = polish_bound(stronger,candidate,active_bands)
                        if candidate>floor:
                            proof,floor = stronger,candidate
                if support is None:
                    row = {"empty":True}
                elif floor is not None and floor>inst.U:
                    row = {"dual":proof,"lower":str(floor)}
                else:
                    hint = None if proof is None else proof.get("suggested_split")
                    if graph.branch_choice is not None:
                        axis,pivot = graph.branch_choice
                        if support[axis][0]<F(pivot)<support[axis][1]:
                            hint = graph.branch_choice
                    if geometric_splits and active_bands is not None:
                        gaps = [((right[0]-left[1])/(hi-lo),e,(left[1]+right[0])/2)
                                for e,((lo,hi),segments) in enumerate(zip(support,active_bands,strict=True)) if hi>lo
                                and (graph.split_edges is None or e in graph.split_edges)
                                for left,right in zip(segments,segments[1:]) if right[0]>left[1]]
                        if gaps:
                            fraction,e,cut = max(gaps)
                            if fraction>=F(1,16):
                                hint = [e,str(cut)]
                    if hint is None:
                        allowed = [e for e in graph.split_edges or () if support[e][0]<support[e][1]]
                        if allowed:
                            e = max(allowed,key=lambda e:support[e][1]-support[e][0])
                            cut = sum(support[e])/2
                        else:
                            e,cut = loc._split(support)
                    else:
                        e,cut = hint[0],F(hint[1])
                    if strong_bin is not None:
                        choices = [o for o in graph.edge_orbits() if not (mask>>o[0]&1) and
                                   (graph.split_edges is None or o[0] in graph.split_edges) and
                                   support[o[0]][0]<strong_bin<support[o[0]][1]]
                        if choices:
                            def balance(orbit):
                                a,b = support[orbit[0]]
                                return len(orbit)*min(strong_bin-a,b-strong_bin)/(b-a),e in orbit
                            axis = max(choices,key=balance)[0]
                            rounded = branch._dyadic_between(*support[axis],strong_bin)
                            if rounded is not None:
                                e,cut = axis,rounded
                    row = {"split":[e,str(cut)]}
                    if descendant_budgets and floor is not None and (prior is None or inst.U-floor<prior[0]*F(9,10)):
                        row["child_budget"] = {"dual":proof,"lower":str(floor)}
                    elif (descendant_budgets and tree.get("ancestor_budgets") is True and floor is not None
                          and marginal_gap is not None and inst.U-floor<=marginal_gap):
                        # Keep the tighter ancestor for interval contraction.
                        # The child's distinct geometric inequality is still
                        # valid throughout its descendants.
                        row["secondary_budget"] = {"dual":proof,"lower":str(floor)}
                if premise is not None:
                    row["cell_marginal"] = premise
                    if radon_closed:
                        row["marginal_radon"] = True
                bands = active_bands
            if coordinate_proof is not None:
                row["cell_coordinates"] = coordinate_proof
            if five_extents:
                row["five_distances"] = five_extents
            if paired:
                row["paired_fragment_projection"] = True
            if paired_costs:
                row["paired_fragment_energy_costs"] = paired_costs
            if contracted:
                row["geometric_contraction"] = contracted
            if cover_contracted:
                row["maximum_contraction"] = cover_contracted
            if local_costs:
                row["local_fragment_costs"] = local_costs
            if proper_costs:
                row["proper_fragment_costs"] = True
            if domain_clip:
                row["proper_fragment_domains"] = domain_clip
            if signed_cones:
                row["signed_force_cones"] = True
            nodes[key] = row
            checkpoint()
            added += 1
            detail = "" if floor is None else f" exact_floor={float(floor):.9f}"
            if "split" in row:
                edge,cut = row["split"]
                detail += f" edge={edge} q={float(F(cut)):.7f}"
                if graph.radial_gram_directions:
                    for child in (2*i+1,2*i+2):
                        radial_child_directions[child] = graph.radial_gram_directions
            print(f"compact tree {mask} node={i} {next(iter(row))}{detail}",flush=True)
            if "split" not in row:
                covered.add(i)
                child = i
                while child:
                    parent = (child-1)//2
                    if str(parent) not in nodes or 2*parent+1 not in covered or 2*parent+2 not in covered:
                        break
                    covered.add(parent)
                    child = parent
        row = nodes[key]
        if "split" in row:
            e,cut = row["split"]
            prior,geometry = inherit_cell_budget(graph,inst,support,row,bands,tree,prior,geometry)
            children = colored_children(mask,support,fixed,order,e,F(cut),maximum,mark)
            siblings = ((2*i+1,*children[0],sign,prior,geometry),(2*i+2,*children[1],sign,prior,geometry))
            if breadth and prior is not None:
                siblings = sorted(siblings,key=lambda child:-sum(budget_minimum(t,a,b) for t,(a,b) in
                                                                  zip(prior[1],child[1],strict=True)))
            if near_first:
                for entry in siblings:
                    push_ranked(entry)
            else:
                pending.extend(siblings if breadth_first else reversed(siblings))
    if missing:
        if checked:
            checkpoint()
        print(f"replayed split duals {mask} open_cells={missing}",flush=True)
    else:
        publish_exclusion_json(mask,"symmetric_tree",packed_colored_tree(tree,roots))


def construction_progress(setup):
    required = set(survivor_masks(setup)) - {setup["candidate"]}
    closed = set(map(int,read_json(DELETIONS))) | set(map(int,read_json(CAPS)["exclusions"]))
    stages = Counter()
    for path in (ARCHIVES/"exclusion").glob("*.json.gz"):
        mask,stage = path.name.removesuffix(".json.gz").split(".")
        closed.add(int(mask))
        stages[stage] += 1
    directory = CHECKPOINTS/"localization"
    paths = {int(path.name.split(".")[0]):path for path in directory.glob("[0-9]*.json.gz")}
    pending = [0]
    leaves = Counter()
    missing = []
    seen = set()
    while pending:
        node_id = pending.pop()
        require(node_id not in seen, "duplicate candidate journal node")
        seen.add(node_id)
        if node_id not in paths:
            missing.append(node_id)
            continue
        with gzip.open(paths[node_id],"rt") as stream:
            prefix = stream.read(2048)
        if prefix.startswith('{"node":'):
            node,_ = json.JSONDecoder().raw_decode(prefix[len('{"node":'):])
        else:
            node = read_json(paths[node_id])["node"]
        if node["kind"]=="split":
            pending.extend(node["children"])
        else:
            leaves[node["kind"]] += 1
    require(set(paths)<=seen, "candidate journal contains unreachable nodes")
    status = {"scope":"construction inventory; exact replay reported separately",
              "U_8":str(UPPER),"L_8_proved":None,"noncandidate_required":len(required),
              "noncandidate_archived":len(closed & required),"noncandidate_open":sorted(required-closed),
              "exclusion_archives_by_stage":dict(stages),"archive_count":len(list(ARCHIVES.rglob("*.json.gz"))),
              "candidate":{"journal_nodes":len(paths),"closed_leaves":sum(leaves.values()),
                           "open_leaves":len(missing),"open_node_ids":sorted(missing),
                           "leaf_kinds":dict(leaves),"complete_archive":CANDIDATE.exists()}}
    base.atomic_archive(RESULTS/"symmetric_construction_progress.json",
                        lambda stream:stream.write((json.dumps(status,indent=2)+"\n").encode()))
    print(json.dumps(status),flush=True)


def main():
    setrlimit(RLIMIT_CORE,(0,0))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", choices=("setup", "subclusters", "caps", "candidate", "candidate-frontier", "candidate-extents", "exclusions", "symmetric", "packing", "force-moments", "force-tree", "star-moments", "face-roots", "face-fragments", "face-packing", "marked-budget", "rebalance-roots", "partitions", "joint-forces", "energy-extents", "stationary-extents", "marginal-roots", "colored-tree", "fragment-primal", "progress", "all"),
                        default="all")
    parser.add_argument("--workers", type=int, choices=range(1, 4), default=3)
    parser.add_argument("--nodes", type=int, default=120)
    parser.add_argument("--localization-nodes", type=int, default=10000)
    parser.add_argument("--extent-round",type=int,default=0,help="apply a verified ordered candidate coordinate box")
    parser.add_argument("--extent-seconds",type=float,default=4,help="proposal time limit for each stationary edge bound")
    parser.add_argument("--fragment-coordinate-seconds",type=float,help="proposal time limit per coordinate in a capped fragment")
    parser.add_argument("--induced-fragments",action="store_true",help="reuse certified smaller colored subsets inside a capped fragment")
    parser.add_argument("--energy-coordinates",action="store_true",help="contract pair energies using fractionally weighted induced fragments")
    parser.add_argument("--seconds-per-node", type=float, default=8)
    parser.add_argument("--compact-moments",action="store_true",help="restrict mixed quartics to selected Gram minors and principal harmonic blocks")
    parser.add_argument("--moment-localizers",action="store_true",help="multiply moment squares by edge and sublevel energy slacks")
    parser.add_argument("--inherited-marginals",action="store_true",help="carry the exact root marginal slack into colored tree cells")
    parser.add_argument("--orbit-maximum",action="store_true",help="split on the maximum squared distance in an edge orbit")
    parser.add_argument("--face-orientations",action="store_true",help="cover all signed height patterns about one anchor triangle in the ordered force tree")
    parser.add_argument("--mixed-minors",action="store_true",help="add anchor Gram minors from distinct row and column quadruples")
    parser.add_argument("--energy-tensors",action="store_true",help="localize the angular Gram at a vertex by its certified incident energy budget")
    parser.add_argument("--virial-localizers",action="store_true",help="localize polynomial squares by rigorous upper envelopes of the stationary virial and its negative")
    parser.add_argument("--geometric-splits",action="store_true",help="rank colored distance splits by covariance with the nonphysical Gram dimensions as well as energy and virial")
    parser.add_argument("--refine-nearby",type=F,help="retry cells inside this exact cutoff gap with a denser radial grid and lifted force, energy and virial constraints")
    parser.add_argument("--rebalance-duals",action="store_true",help="rebalance mixed residuals into box rows and exact radial multipliers in every open cell")
    parser.add_argument("--repair-only",action="store_true",help="try the saved split duals without constructing new cells")
    parser.add_argument("--marginal-gap",type=F,help="apply cell marginal refinements only within this cutoff gap")
    parser.add_argument("--cell-rays",action="store_true",help="try an LP with transferred polynomial Gram factors before solving a new cell SDP")
    parser.add_argument("--penalty-orbits",type=int,choices=range(9),default=0,help="cover high and low root marginal penalties on this many edge orbits")
    parser.add_argument("--penalty-divisor",type=int,choices=range(1,33),default=3,help="denominator of the root budget fraction used for a penalty split")
    parser.add_argument("--budget-bands",action="store_true",help="solve each cell on all disjoint radial intervals allowed by its inherited penalty budget")
    parser.add_argument("--descendant-budgets",action="store_true",help="pass a stronger certified cell-specific marginal budget to both children")
    parser.add_argument("--geometric-budget",action="store_true",help="couple inherited radial penalties to the nonnegative quadratic geometric terms of the root dual")
    parser.add_argument("--contract-geometric-budget",action="store_true",help="contract cell intervals using the separable quadratic minorants of ancestor budgets")
    parser.add_argument("--breadth-first",action="store_true",help="process shallow colored cells first and prioritize the sibling consuming more marginal budget")
    parser.add_argument("--sparse-box-cuts",action="store_true",help="use fewer box inequalities and radial samples in large mixed-moment cell proposals")
    parser.add_argument("--cell-marginals",action="store_true",help="certify local disjoint radial domains before splitting an open colored cell")
    parser.add_argument("--diameter-bins",type=int,choices=range(17),default=0,help="partition a colored tree by a longest weak edge and its distance bin")
    parser.add_argument("--ordered-axes",type=int,choices=range(4),default=0,help="fix the largest edge of successive automorphism orbits before solving the root")
    parser.add_argument("--cell-coordinates",type=int,choices=range(57),default=0,help="bound squared distances in each colored cell with its ordered stationary force model")
    parser.add_argument("--frame-extents",action="store_true",help="add a certified reference-frame rank cone and quadratic Morse envelopes to cell coordinate bounds")
    parser.add_argument("--clique-minors",action="store_true",help="add rank equations and scalar squares on dense five-vertex subsets away from the fixed Gram origin")
    parser.add_argument("--ancestor-budgets",action="store_true",help="retain the preceding two geometric sublevel inequalities when a child provides a stronger bound")
    parser.add_argument("--mean-bins",type=int,choices=(0,*range(2,17)),default=0,help="partition an orbit's mean squared distance while preserving its relabeling symmetry")
    parser.add_argument("--shell-cut",type=F,help="split up to four squared distances together and identify equivalent bin assignments")
    parser.add_argument("--shell-kind",choices=("weak","strong"),default="weak",help="edge class for a shell partition")
    parser.add_argument("--maximum-strong-cut",type=F,help="cover a common short strong-edge box and the possible orbits of the longest stretched strong edge")
    parser.add_argument("--strong-bin-splits",type=F,help="prefer ordinary orbit splits that settle which strong edges cross a common squared-distance threshold")
    parser.add_argument("--outer-shell-cut",type=F,help="enumerate strong-edge shell assignments modulo automorphisms after excluding counts by energy and virial")
    parser.add_argument("--stretch-counts",action="store_true",help="use integral bounds on stretched strong bonds from the parent and induced-subcluster energy budgets")
    parser.add_argument("--joint-radial-gram",action="store_true",help="couple all linear and squared edge coordinates in one quartic moment Gram matrix")
    parser.add_argument("--rank-distance-cuts",action="store_true",help="certify subcluster squared-distance variance using exact centered Gram eigenvalue brackets")
    parser.add_argument("--rank-envelope",action="store_true",help="fit a radial energy/virial LP with adaptive rank-distance cuts, and use it as a first pass in colored trees")
    parser.add_argument("--rank-envelope-only",action="store_true",help="run a separate colored tree with only the radial LP proposals")
    parser.add_argument("--resume-radial-tree",action="store_true",help="use full moment relaxations on outstanding cells of a radial LP journal")
    parser.add_argument("--scan-shell-ranks",action="store_true",help="scan every shell orbit for a single energy/virial rank-distance certificate")
    parser.add_argument("--scan-shell-bundles",action="store_true",help="scan outstanding shell orbits using separable energy/virial rank-distance LP certificates")
    parser.add_argument("--polish-splits",action="store_true",help="re-solve parents of pending cells before further subdivision")
    parser.add_argument("--polish-roots-only",action="store_true",help="re-solve just the open root cases with the current fragment covers")
    parser.add_argument("--joint-frontier",action="store_true",help="continue from the verified intersection of two previously explored covers")
    parser.add_argument("--fragment-geometry",action="store_true",help="retain the unconditional quadratic square terms of each induced fragment profile")
    parser.add_argument("--project-fragment-squares",dest="fragment_geometry",action="store_const",const="projected",
                        help="recover additional quadratic fragment terms by exact projection of mixed square factors")
    parser.add_argument("--quartic-fragment-squares",dest="fragment_geometry",action="store_const",const="radial_quartic",
                        help="retain fragment square terms involving up to two radial variables in the compact quartic basis")
    parser.add_argument("--face-weight",type=int,choices=range(len(FACE_WEIGHTS)),action="append",help="select a marked five-vertex energy objective")
    parser.add_argument("--marked-pair",action="store_true",help="split two guests by the sign of their volumes about a shared strong triangle")
    parser.add_argument("--height-partition",action="store_true",help="cover all joint signed-volume patterns of the common guests of a strong anchor triangle")
    parser.add_argument("--normal-volume-forces",action="store_true",help="enforce the anchor normal-force equations multiplied by each guest height in a height partition")
    parser.add_argument("--signed-trilateration",action="store_true",help="contract distances with the covered mirror pattern and branch on anchor distances")
    parser.add_argument("--spherical-kernels",action="store_true",help="include spherical-average inequalities on vertex subsets")
    parser.add_argument("--moment-forces",action="store_true",help="project each vertex force onto all incident directions using polynomial gamma profiles")
    parser.add_argument("--exterior-moments",action="store_true",help="add area and signed-volume Gram matrices to compact moments")
    parser.add_argument("--angular-moments",action="store_true",help="apply spherical harmonic Gram constraints to each vertex star")
    parser.add_argument("--spectral-moments",action="store_true",help="separate negative directions of five-vertex moment matrices in a second solve")
    parser.add_argument("--transport-forces",action="store_true",help="couple radial marginals by projected stationary force equations")
    parser.add_argument("--star-shell-cut",type=F,help="cover threshold patterns of strong edges at the most tightly constrained vertex")
    parser.add_argument("--scan-frame-groups",type=int,default=0,help="try one enclosing Cartesian frame proof for nearby combined root cells")
    parser.add_argument("--group-moments",action="store_true",help="also use common order and energy premises in an enclosing moment proof")
    parser.add_argument("--six-point-maximum",action="store_true",help="order all distances in a fully strong six-point subset by their maximum")
    parser.add_argument("--six-point-energy",type=F,help="split the ordered six-point subset at this certified energy level")
    parser.add_argument("--embedded-cover",type=int,nargs=2,metavar=("SIZE","CODE"),help="intersect two compatible labeled subcluster covers before solving the parent")
    parser.add_argument("--propagate-embedded-cover",type=int,nargs=2,metavar=("SIZE","CODE"),help="transfer shared subcluster distances and orders into each parent cell")
    parser.add_argument("--paired-fragment-energies",action="store_true",help="bound the energies of two overlapping fragments on compatible labeled placements")
    parser.add_argument("--weighted-rank",action="store_true",help="separate centered Gram rank cuts with integer vertex multiplicities")
    parser.add_argument("--scaled-fragments",action="store_true",help="apply colored fragment bounds after uniform dilation with certified color changes")
    parser.add_argument("--fragment-tree-costs",action="store_true",help="pull nonstationary fragment-tree frontier bounds into each parent cell")
    parser.add_argument("--fragment-frontier-domains",action="store_true",help="contract a proper tree with certified lower-size distance covers")
    parser.add_argument("--fragment-energy-partition",action="store_true",help="partition shared-triangle five-point fragments by their certified energy sublevel")
    parser.add_argument("--fragment-energy-level",type=F,help="threshold within the verified five-point energy cover")
    parser.add_argument("--plane-tensors",action="store_true",help="apply planar harmonic Gram constraints perpendicular to selected axes")
    parser.add_argument("--dilated-fragments",action="store_true",help="apply unconditional fragment floors at several uniform dilations")
    parser.add_argument("--sparse-sextic",action="store_true",help="lift selected rank and radial tensor constraints to degree six")
    parser.add_argument("--force-covariance",action="store_true",help="share force residual moments with incident squared distances")
    parser.add_argument("--contact-counts",action="store_true",help="enforce integer contact counts from five- and six-vertex distance obstructions")
    parser.add_argument("--fragment-profiles",action="store_true",help="retain edge-dependent terms of unconditional fragment duals")
    parser.add_argument("--cell-fragment-costs",action="store_true",help="raise each induced fragment floor by the radial costs certified on that cell's edge intervals")
    parser.add_argument("--fragment-bin-costs",action="store_true",help="retain edge-dependent radial costs in each admissible maximum-distance bin of five-vertex fragments")
    parser.add_argument("--fragment-gradients",action="store_true",help="bound the energy released by moving seven-vertex fragments along the forces of the deleted atom")
    parser.add_argument("--moment-backend", choices=("clarabel", "dsdp"), default="clarabel")
    parser.add_argument("--moment-degree", type=int, choices=(4, 6), default=4)
    parser.add_argument("--cover-cell",type=int,help="construct a single zero-based interval in a moment cover")
    parser.add_argument("--cover-cut",action="append",type=F,help="interior squared distance, repeat in increasing order")
    parser.add_argument("--cover-segments", type=int, default=1, help="split a capped fragment along a fixed edge and reuse PSD factors")
    parser.add_argument("--cover-maximum",action="store_true",help="cover a proper fragment by bins of the largest squared distance in an edge orbit")
    parser.add_argument("--nested-cover-floors",action="store_true",help="certify a proper-fragment maximum cover using smaller maximum profiles inside each bin")
    parser.add_argument("--cover-weak-maximum",action="store_true",help="use the longest edge of a weak orbit in a maximum cover")
    parser.add_argument("--proper-tree",action="store_true",help="resume a capped proper fragment with ordered binary moment cells")
    parser.add_argument("--proper-floor",type=F,help="stop each proper-fragment branch at this certified lower target")
    parser.add_argument("--proper-face",action="store_true",help="partition a proper fragment tree by all relative height signs about a strong triangle")
    parser.add_argument("--proper-boundary",action="store_true",help="cover an interior stationary proper minimum and all possible active distance or color boundaries")
    parser.add_argument("--fragment-ceiling", type=F, help="condition a fragment on this energy ceiling")
    parser.add_argument("--fragment-size", type=int, choices=(5, 6, 7, 8), default=8)
    parser.add_argument("--force", action="store_true", help="resume open trees with curved force rows")
    parser.add_argument("--strengthen", action="store_true",
                        help="add Radon box contraction and spectral cuts to the force search")
    parser.add_argument("--fragment-support", action="store_true",
                        help="contract edge intervals using proved graph-specific fragment budgets")
    parser.add_argument("--depth-first", action="store_true",
                        help="visit newly split children before other open force boxes")
    parser.add_argument("--near-cutoff-first", action="store_true",
                        help="prioritize graphs whose saved lower bounds are nearest the energy cutoff")
    parser.add_argument("--candidate-projections",action="store_true", help="impose the projected normal force equations for all surviving mirror placements")
    parser.add_argument("--candidate-simplex",action="store_true",help="use the shared Morse energy budget to bound simplex heights")
    parser.add_argument("--candidate-normal-force", action="store_true", help="contract pair forces normal to each three-point face")
    parser.add_argument("--candidate-schur", action="store_true", help="bound the three-dimensional Schur complement on each distance ball")
    parser.add_argument("--candidate-trilateration", action="store_true",
                        help="intersect mirror placements of each vertex about three-point frames")
    parser.add_argument("--candidate-frame", action="store_true", help="use frame rank and force residual cuts during distance contraction")
    parser.add_argument("--candidate-lifts", action="store_true",
                        help="add Radon contraction and adaptive Morse lift rows to candidate distance solves")
    parser.add_argument("--graph-seconds", type=float, default=90,
                        help="wall-clock budget per graph in each branching pass")
    parser.add_argument("--mask", type=int, action="append",
                        help="restrict an exclusions run to these graph masks")
    parser.add_argument("--rounds", type=int, default=1, help="number of branch-and-bound passes")
    parser.add_argument("--cap-jobs", type=int, default=200, help="budget for nonstationary capped fragments")
    args = parser.parse_args()
    require(args.embedded_cover is None or args.phase=="colored-tree" and args.fragment_tree_costs and args.embedded_cover[0] in SIZES,
            "embedded parent roots require a proper fragment and its proved frontier")
    require(args.propagate_embedded_cover is None or args.phase=="colored-tree" and args.fragment_tree_costs,
            "paired fragment projection requires proved fragment frontiers")
    require(not args.paired_fragment_energies or args.propagate_embedded_cover is not None,"paired energy bounds require a selected fragment cover")
    require(args.six_point_energy is None or args.six_point_maximum and args.fragment_tree_costs,
            "six-point energy needs an ordered six-point subset and its fragment frontier")
    require(args.nodes > 0 and args.localization_nodes > 0 and args.seconds_per_node > 0
            and args.rounds > 0 and args.cap_jobs > 0 and args.graph_seconds > 0
            and args.extent_seconds>0 and args.extent_round>=0,
            "search limits must be positive")
    require(not args.strengthen or args.force, "--strengthen requires --force")
    require(not args.fragment_support or args.strengthen, "--fragment-support requires --strengthen")
    require(not args.depth_first or args.strengthen, "--depth-first requires --strengthen")
    require(not args.mask or args.phase in ("symmetric", "exclusions", "force-moments", "force-tree", "star-moments", "face-roots", "marked-budget", "rebalance-roots", "partitions", "joint-forces", "energy-extents", "stationary-extents", "marginal-roots", "colored-tree","fragment-primal"),
            "--mask needs an exclusion or moment construction phase")
    require(args.fragment_size==N or args.phase in ("symmetric","fragment-primal"), "fragment size requires a fragment calculation")
    require(not args.proper_tree or args.phase=="symmetric" and args.fragment_size in SIZES and args.fragment_ceiling is not None,
            "proper fragment tree requires a capped five- to seven-vertex symmetric phase")
    require(args.proper_floor is None or args.proper_tree and args.proper_floor<=args.fragment_ceiling,
            "a proper lower target requires a tree with a covering sublevel")
    require(not args.fragment_frontier_domains or args.proper_tree and args.fragment_tree_costs,
            "proper distance covers require embedded fragment trees")
    require(not args.fragment_energy_partition or (args.proper_tree or args.phase=="colored-tree") and args.fragment_tree_costs and args.fragment_size>5,
            "induced energy partitions require a larger proper fragment")
    require(args.fragment_energy_level is None or args.fragment_energy_partition,"an energy threshold requires a fragment partition")
    require(args.fragment_ceiling is None or args.phase in ("symmetric","fragment-primal") and args.fragment_size<N,
            "a fragment ceiling needs a proper fragment")
    require(args.cover_segments>=1 and (args.cover_segments==1 or args.fragment_ceiling is not None),
            "a moment cover needs a capped fragment")
    require(args.cover_cell is None or args.cover_segments>1 and 0<=args.cover_cell<args.cover_segments,
            "invalid requested cover cell")
    require(args.cover_cut is None or len(args.cover_cut)==args.cover_segments-1,"provide every interior cut")
    from verify_morse8_rho6 import computation_phase
    slots = args.workers if args.phase in ("all","caps","exclusions","subclusters") else 1
    with computation_phase(replaying=False,slots=slots):
        seal = construct(args)
    if seal:
        subprocess.run([sys.executable, "-B", str(HERE / "verify_morse8_rho6.py"), "--seal"],
                       check=True, env=os.environ | THREADS)


def construct(args):
    global STOP
    frame = args.candidate_projections or args.candidate_frame or args.candidate_schur or args.candidate_simplex or args.candidate_normal_force
    triangulate = args.candidate_projections or args.candidate_trilateration or args.candidate_simplex or args.candidate_normal_force
    candidate_options = dict(strengthen=args.candidate_lifts or frame or triangulate, frame=frame,
                             triangulate=triangulate, schur=args.candidate_schur,
                             normal_force=args.candidate_normal_force, simplex=args.candidate_simplex, projections=args.candidate_projections,
                             extent_round=args.extent_round)
    context = get_context("fork")
    STOP = context.RawValue("b", 0)
    signal.signal(signal.SIGINT, request_stop)
    limit = (6 << 30) // (args.workers + 1)
    # These phases run in the main process, with no process pool.
    if args.sparse_sextic and args.workers == 1 and args.phase in ("colored-tree", "symmetric"):
        limit = 6_000_000_000
    soft, hard = getrlimit(RLIMIT_AS)
    setrlimit(RLIMIT_AS, (limit if soft < 0 else min(limit, soft), hard))
    (ARCHIVES / "exclusion").mkdir(parents=True, exist_ok=True)
    CHECKPOINTS.mkdir(parents=True, exist_ok=True)
    setup = prepare()
    if args.phase=="candidate-extents":
        candidate_extents(setup,args.rounds,args.seconds_per_node)
        return
    if args.phase == "progress":
        construction_progress(setup)
        return
    if args.phase == "setup":
        construct_rigidity(setup)
        return
    if args.phase in ("candidate","candidate-frontier"):
        localize(setup, args.seconds_per_node, args.localization_nodes,
                 frontier_only=args.phase=="candidate-frontier", **candidate_options)
        return
    instance = instance_from_setup(setup)
    if args.phase=="fragment-primal":
        require(args.mask and (args.fragment_size==N or args.fragment_ceiling is not None),"Cartesian bound requires a graph and proper-fragment target")
        if args.fragment_size==N:
            require(set(args.mask)<=set(survivor_masks(setup)),"unknown octamer graph")
        short_cut = construct_support_separation(instance)
        child = replace(instance,n=args.fragment_size,U=UPPER if args.fragment_size==N else args.fragment_ceiling,is_stationary=False)
        for code in args.mask:
            fragment_primal(child,code,short_cut)
        return
    if args.phase in ("symmetric","packing","force-moments","force-tree","star-moments","face-roots","face-fragments","face-packing","marked-budget","rebalance-roots","partitions","joint-forces","energy-extents","stationary-extents","marginal-roots","colored-tree"):
        short_cut = construct_support_separation(instance)
        if args.fragment_size < N:
            instance = replace(instance, n=args.fragment_size, is_stationary=False)
            pending = args.mask or [0, 1]
        else:
            archived = {int(p.name.split(".")[0]) for p in (ARCHIVES / "exclusion").glob("*.json.gz")}
            pending = sorted(set(survivor_masks(setup)) - {setup["candidate"]} - archived
                             - set(map(int, read_json(DELETIONS))) - set(map(int, read_json(CAPS)["exclusions"])))
            if args.mask:
                pending = [mask for mask in pending if mask in args.mask]
            if args.near_cutoff_first and args.phase in ("symmetric","energy-extents","stationary-extents","marginal-roots","colored-tree","marked-budget","rebalance-roots"):
                def moment_priority(mask):
                    row = best_moment_root(mask)
                    return (-F(row["lower"]) if row is not None else comb(N,2),mask)
                pending.sort(key=moment_priority)
        if args.phase=="face-fragments":
            face_fragment_sweep(instance,short_cut,args.seconds_per_node,args.moment_degree,args.compact_moments,args.face_weight)
            return
        if args.phase=="rebalance-roots":
            rebalance_roots(instance,pending,short_cut)
            return
        if args.phase=="marked-budget":
            marked_budget_sweep(instance,short_cut,pending)
            return
        if args.phase=="face-packing":
            face_packing(instance,short_cut,pending)
            return
        if args.phase == "stationary-extents":
            for mask in pending:
                stationary_extent_root(instance,mask,short_cut,args)
            return
        if args.phase == "joint-forces":
            for mask in pending:
                joint_force_root(instance,mask,short_cut)
            return
        if args.phase == "marginal-roots":
            for mask in pending:
                marginal_root(instance,mask,short_cut,args.seconds_per_node,args.rounds,
                              forces=args.moment_forces or args.force_covariance,exterior=args.exterior_moments,
                              angular=args.angular_moments,covariance=args.force_covariance)
            return
        if args.phase == "colored-tree":
            for mask in pending:
                if stopping():
                    return
                colored_tree(instance,mask,short_cut,args.seconds_per_node,args.nodes,args.graph_seconds,
                             forces=args.moment_forces or args.force_covariance,profiles=args.fragment_profiles,
                             inherit=args.inherited_marginals,maximum=args.orbit_maximum,
                             covariance=args.force_covariance,angular=args.angular_moments,
                             exterior=args.exterior_moments,contacts=args.contact_counts,spectral=args.spectral_moments,
                             diameter_bins=args.diameter_bins,planes=args.plane_tensors,cell_marginals=args.cell_marginals,
                             ordered_axes=args.ordered_axes,energy_tensors=args.energy_tensors,
                             cell_coordinates=args.cell_coordinates,coordinate_seconds=args.extent_seconds,marked_pair=args.marked_pair,
                             virial_localizers=args.virial_localizers,geometric_splits=args.geometric_splits,
                             nearby_refinement=args.refine_nearby,marginal_gap=args.marginal_gap,cell_rays=args.cell_rays,
                             sparse_box_cuts=args.sparse_box_cuts,penalty_orbits=args.penalty_orbits,
                             penalty_divisor=args.penalty_divisor,budget_bands=args.budget_bands,
                             descendant_budgets=args.descendant_budgets,height_partition=args.height_partition,breadth=args.breadth_first,
                             normal_volume_forces=args.normal_volume_forces,signed_trilateration=args.signed_trilateration,
                             rebalance=args.rebalance_duals or args.repair_only,repair_only=args.repair_only,
                             geometric_budget=args.geometric_budget,frame_extents=args.frame_extents,clique_minors=args.clique_minors,
                             ancestor_budgets=args.ancestor_budgets,mean_bins=args.mean_bins,polish_splits=args.polish_splits,
                             fragment_geometry=args.fragment_geometry,
                             shell_cut=args.shell_cut,shell_kind=args.shell_kind,mixed_minors=args.mixed_minors,
                             contract_geometry=args.contract_geometric_budget,cell_fragments=args.cell_fragment_costs,
                             strong_maximum=args.maximum_strong_cut,stretch_counts=args.stretch_counts,
                             joint_radial=args.joint_radial_gram,strong_bin=args.strong_bin_splits,rank_distances=args.rank_distance_cuts,
                             rank_envelope=args.rank_envelope,rank_only=args.rank_envelope_only,outer_shell=args.outer_shell_cut,
                             resume_radial=args.resume_radial_tree,scan_shell_ranks=args.scan_shell_ranks,
                             scan_shell_bundles=args.scan_shell_bundles,roots_only=args.polish_roots_only,
                             bin_costs=args.fragment_bin_costs,sparse_sextic=args.sparse_sextic,fragment_gradients=args.fragment_gradients,
                             joint_frontier=args.joint_frontier,transport_forces=args.transport_forces,weighted_rank=args.weighted_rank,
                             scaled_fragments=args.scaled_fragments,fragment_tree_costs=args.fragment_tree_costs,
                             star_shell=args.star_shell_cut,near_first=args.near_cutoff_first,energy_partition=args.fragment_energy_partition,
                             energy_level=args.fragment_energy_level,scan_frame_groups=args.scan_frame_groups,
                             group_moments=args.group_moments,six_maximum=args.six_point_maximum,six_energy=args.six_point_energy,
                             embedded_cover=args.embedded_cover,propagate_cover=args.propagate_embedded_cover,paired_energies=args.paired_fragment_energies)
            return
        if args.phase == "partitions":
            partition_sweep(instance,pending,short_cut,args.seconds_per_node,args.cap_jobs,args.moment_localizers)
            return
        if args.phase == "face-roots":
            for mask in pending:
                if stopping():
                    return
                box = normal_face_support(instance,mask,sdp.initial_box(instance,mask),table_bounds(),short_cut)
                if box is None:
                    publish_exclusion_json(mask,"normal_faces",{"mask":mask})
                    print(f"normal face root excluded {mask}",flush=True)
            return
        if args.phase == "star-moments":
            star_sweep(instance,pending,short_cut,args.seconds_per_node,args.moment_localizers)
            return
        if args.phase == "force-tree":
            for mask in pending:
                if stopping():
                    return
                force_moment_tree(instance,mask,short_cut,args)
            return
        if args.phase == "force-moments":
            if args.near_cutoff_first:
                pending.sort(key=lambda mask: (-saved_graph_floor(mask), mask))
            for mask in pending:
                if stopping():
                    break
                force_moment_root(instance,mask,short_cut,args.seconds_per_node,args.fragment_support,args.inherited_marginals,args.rounds)
            return
        if args.phase == "packing":
            pack_fragments(pending)
            return
        for mask in pending:
            if stopping():
                break
            if args.fragment_ceiling is not None:
                require(instance.n<N,"a conditional moment needs a proper fragment")
                child = replace(instance,U=args.fragment_ceiling)
                if args.proper_tree:
                    proper_fragment_tree(child,mask,short_cut,args)
                elif args.cover_segments>1:
                    fragment_cover(child,mask,short_cut,args.seconds_per_node,args.cover_segments,args.moment_backend,args.moment_localizers,args.cover_cell,args.cover_cut,args.cover_maximum,args.nested_cover_floors,args.cover_weak_maximum)
                else:
                    capped_moment(child,mask,short_cut,args.seconds_per_node,args.moment_backend,args.moment_localizers,
                                  compact=args.compact_moments,mixed_minors=args.mixed_minors,spectral=args.spectral_moments,
                                  coordinate_seconds=args.fragment_coordinate_seconds,induced_fragments=args.induced_fragments,
                                  nested=args.nested_cover_floors,extended=args.moment_degree==6,sparse_sextic=args.sparse_sextic)
            else:
                require(not args.moment_localizers or instance.is_stationary,"fragment energy localizers need a cap")
                symmetric_root(instance,mask,short_cut,args.seconds_per_node,args.moment_degree==6,
                               args.moment_backend,args.moment_localizers,args.compact_moments,
                               spherical=args.spherical_kernels,forces=args.moment_forces or args.force_covariance,
                               profiles=args.fragment_profiles,exterior=args.exterior_moments,
                               angular=args.angular_moments,covariance=args.force_covariance,
                               contacts=args.contact_counts,spectral=args.spectral_moments,sparse_sextic=args.sparse_sextic,
                               planes=args.plane_tensors,energy_coordinates=args.energy_coordinates or args.phase=="energy-extents",
                               skip_unchanged=args.phase=="energy-extents",dilations=args.dilated_fragments,
                               mixed_minors=args.mixed_minors,energy_tensors=args.energy_tensors,
                               virial_localizers=args.virial_localizers,clique_minors=args.clique_minors,
                               fragment_geometry=args.fragment_geometry,stretch_counts=args.stretch_counts,joint_radial=args.joint_radial_gram,
                               rank_distances=args.rank_distance_cuts,rank_envelope=args.rank_envelope or args.rank_envelope_only)
        return
    short_cut = construct_support_separation(instance) if args.fragment_support else None
    candidate = setup["candidate"]
    masks = survivor_masks(setup)
    require(not args.mask or set(args.mask) <= set(masks) - {candidate}, "unknown exclusion mask")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=context) as pool:
        candidate_job = None
        if args.phase == "all" and args.workers > 1:
            candidate_job = pool.submit(localize, setup, args.seconds_per_node, args.localization_nodes,
                                        **candidate_options)
        deletions = construct_subclusters(pool, instance, masks, candidate, args.seconds_per_node)
        if args.phase == "subclusters":
            return
        caps = {}
        if args.phase in ("caps", "all") or CAPS.exists():
            caps = construct_caps(pool, instance, masks, candidate, deletions, args.seconds_per_node, args.cap_jobs)
        if args.phase == "caps":
            return
        excluded = deletions.keys() | caps.keys()
        pending = [mask for mask in masks if mask != candidate and str(mask) not in excluded]
        if args.mask:
            selected = set(args.mask)
            pending = [mask for mask in pending if mask in selected]
        if args.near_cutoff_first:
            pending.sort(key=lambda mask: (-saved_graph_floor(mask), mask))
        elif args.force:
            # Give the graphs with wide strong-edge support an early start in deeper passes.
            degree_order = 1 if args.fragment_support and args.nodes > 25 else -1
            pending.sort(key=lambda mask: (degree_order * mask.bit_count(), mask))
        final_stage = "force_branch" if args.force else "branch_and_bound"
        stages = (*STAGES[:2], *((final_stage,) * args.rounds))
        if args.phase == "all" and not args.force:
            stages = (*stages, "force_branch")
        for stage in stages:
            if not pending:
                break
            task = partial(exclusion_task, instance, stage, args.seconds_per_node, args.nodes,
                           graph_seconds=args.graph_seconds, strengthen=args.strengthen,
                           short_cut=short_cut, depth_first=args.depth_first)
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
        if candidate_job is not None:
            candidate_job.result()
    if args.phase == "all" and candidate_job is None:
        localize(setup, args.seconds_per_node, args.localization_nodes, **candidate_options)
    if pending:
        raise SystemExit(f"{len(pending)} non-candidate graphs remain open; rerun to resume")
    return args.phase == "all"


if __name__ == "__main__":
    main()
