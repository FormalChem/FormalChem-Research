"""Construct the exact-replayable Lennard-Jones octamer certificates."""

import argparse
from collections.abc import Mapping
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from fractions import Fraction as F
from functools import lru_cache
import gzip
from io import TextIOWrapper
import json
from math import isfinite
import subprocess
import sys
from time import monotonic

from . import verify_lj2d_8 as verifier
from .run_lj2d_4_7 import canonical_witness, write_archive
from .verify_lj2d_4_7 import configure_process
from .verify_lj2d_8 import RESULTS, SIZES, TAU, UPPER, read_json, require, write_json


def prepare():
    from ..core.localization import certify_witness
    from ..core.potentials import LJSpec
    from ..core.separation import prove_separation

    lower, _, _, census = verifier.graph_inputs()
    potential = LJSpec()
    row = next(row["minimum"] for row in read_json(verifier.SURVEY)["lj_2d"] if row["n"] == 8)
    points = tuple(tuple(map(F, p)) for p in row["coordinates_extended_precision"])
    mask, points = canonical_witness(points, potential)
    witness = certify_witness(points, potential, UPPER)
    with verifier.separation_diameter(UPPER, lower, replay=False):
        separation = prove_separation(2, 8, potential, UPPER, lower, TAU, try_force_cases=False)
    write_json(RESULTS / "setup.json", {
        "U_8": str(UPPER), "candidate": mask, "coordinates": [list(map(str, p)) for p in points],
        "witness_energy_upper": str(witness.bounds()[1]),
        "prior_lower_bounds": {str(k): str(v) for k, v in lower.items()},
        "separation": verifier.base.separation_record(separation), "census": census,
    })
    print(f"setup candidate={mask} graphs=6996/4066 r_min={separation.r_min} "
          f"diameter={separation.diameter} strict={separation.excludes_short_weak_edges}", flush=True)


def rigidity(points):
    from ..core.localization import certify_krawczyk, certify_rigidity_ball
    from ..core.potentials import LJSpec

    potential = LJSpec()
    krawczyk = certify_krawczyk(points, potential, UPPER)
    try:
        _, payload = certify_rigidity_ball(krawczyk, potential, radius=F(1, 16))
    except ValueError:
        _, payload = certify_rigidity_ball(krawczyk, potential)
    write_json(RESULTS / "rigidity.json", payload)
    print(f"160-bit rigidity R_max={payload['R_max']}", flush=True)


def pad_psd_dual(model, result, *, objective=None, constant=0):
    from ..core.relaxation_sdp import certificate_bound

    cert = result.certificate
    missing = len(model.psd_cones)-len(cert["factors"])
    certificate = cert | {"factors": [*cert["factors"], *([] for _ in range(missing))]}
    return replace(result, certificate=certificate,
                   lower=certificate_bound(model, certificate, objective=objective, constant=constant))


def write_compressed_json(path, value):
    def save(stream):
        with gzip.GzipFile(fileobj=stream, mode="wb", compresslevel=2, mtime=0) as zipped:
            with TextIOWrapper(zipped, encoding="utf-8") as output:
                json.dump(value, output, separators=(",", ":"))
    write_archive(path, save)


def read_compressed_json(path):
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        return json.load(stream, object_pairs_hook=verifier.base.unique_keys)


class LocalizationReceipts(Mapping):
    def __init__(self, folder, keys=()):
        self.folder = folder
        self.keys_on_disk = set(keys)
        folder.mkdir(exist_ok=True)

    def __len__(self):
        return len(self.keys_on_disk)

    def __iter__(self):
        return iter(self.keys_on_disk)

    def __getitem__(self, key):
        if key not in self.keys_on_disk:
            raise KeyError(key)
        return read_compressed_json(self.folder / f"{key}.json.gz")

    def add(self, key, value):
        require(key.isdecimal() and key not in self.keys_on_disk, "duplicate localization receipt")
        write_compressed_json(self.folder / f"{key}.json.gz", value)
        self.keys_on_disk.add(key)


def localize(instance, mask, lower, max_nodes, seconds):
    from ..core import localization as loc, relaxation_sdp as sdp
    from ..core.potentials import LJSpec
    from ..core.schema import CertArchiveSpec, CertNode

    path = RESULTS / "localization.json.gz"
    if path.is_file():
        return
    potential = LJSpec()
    payload = read_json(RESULTS / "rigidity.json")
    root = verifier.base.candidate_root(instance, mask, lower, planar=True)
    _, refs, replay = loc._root_references(root, payload, potential)
    require(len(refs) == 1, "candidate does not have one ordered representative")
    d_max, gram_cutoff = F(payload["D_max"]), loc._gram_cutoff(payload)
    checkpoint = RESULTS / "checkpoints" / "candidate.json.gz"
    previous = checkpoint.with_suffix("")
    receipt_folder = checkpoint.parent / "candidate_receipts"
    if checkpoint.is_file() or previous.is_file():
        data = read_compressed_json(checkpoint) if checkpoint.is_file() else read_json(previous)
        require(data["radius"] == payload["R_max"], "candidate checkpoint rigidity radius differs")
        pending = [(i, tuple((F(lo), F(hi)) for lo, hi in box)) for i, box in data["pending"]]
        nodes, next_id = data["nodes"], data["next_id"]
        receipts = LocalizationReceipts(receipt_folder, data.get("receipt_keys", ()))
        for key, value in data.get("receipts", {}).items():
            receipts.add(key, value)
        del data
    else:
        pending, nodes, next_id = [(0, root.box)], [], 1
        receipts = LocalizationReceipts(receipt_folder)
    started = monotonic()
    solved = 0
    with verifier.base.candidate_support(root, lower, planar=True) as factory:
        @lru_cache(maxsize=1)
        def build(box):
            return factory(root, box)

        def make_base(_, box):
            return build(box)

        while pending:
            node_id, inherited = pending.pop()
            box = loc._clip_order(inherited, root.order)
            analytic = loc._analytic_leaf(root, box, potential, refs, replay, d_max)
            receipt = None
            if analytic is not None:
                closure, representative = analytic
                receipt = {"closure": closure, "representative": representative}
            else:
                tight = factory.keywords["reduce_box"](box)
                lo, hi = zip(*tight)
                width = sum((b-a)**2 for a, b in tight)
                contains_ref = all(a <= q <= b for (a, b), q in zip(tight, refs[0].distances, strict=True))
                if not contains_ref:
                    kind = "energy"
                    objective = loc._objective(root, box, refs, kind, 0, make_base, sdp)
                    model, terms, offset = objective
                    model = verifier.candidate_reference_model(model, refs[0].distances)
                    feasibility = kind == "energy" and width > 20*d_max

                    def propose(actual):
                        if not feasibility:
                            return sdp.solve(actual, objective=terms, constant=offset, seconds=seconds)
                        slim = replace(actual, psd_cones=actual.psd_cones[:2])
                        proposal = sdp.solve(slim, objective={}, seconds=seconds)
                        if proposal.certificate is not None and proposal.certificate["farkas"]:
                            return pad_psd_dual(actual, proposal)
                        return replace(proposal, certificate=None)

                    result = propose(model)
                    solved += 1
                    cuts = ()
                    if result.primal is not None and (
                            feasibility or (result.lower is not None and result.lower <= UPPER)):
                        cuts = sdp.spectral_cuts(model, result.primal)
                        if cuts:
                            model = verifier.candidate_cut_model(model, cuts)
                            result = propose(model)
                            solved += 1
                    cert = result.certificate
                    if cert is not None:
                        exact = loc.check_sdp_proposal(kind, (model, terms, offset), cert)
                        closure = loc._objective_leaf(kind, exact, UPPER, d_max, gram_cutoff)
                        if closure is not None:
                            cert = cert | {"reference_distances": list(map(str, refs[0].distances))}
                            if cuts:
                                cert = cert | {"rank_cuts": cuts}
                            receipt = {"closure": closure, "representative": 0, "objective": kind,
                                       "proof": cert, "lower": None if exact is None else str(exact)}
            if receipt is not None:
                key = str(node_id)
                receipts.add(key, receipt)
                kinds = {"excluded_energy": "dual", "excluded_farkas": "farkas",
                         "order_infeasible": "order_infeasible", "excluded_distance": "dual"}
                kind = kinds.get(receipt["closure"], "localized")
                nodes.append(CertNode(node_id, kind, certificate=key).to_json())
            else:
                require(next_id+2 <= max_nodes, f"candidate localization still open at {node_id}")
                if contains_ref:
                    def score(e):
                        q = refs[0].distances[e]
                        return max(hi[e]-q, q-lo[e])
                else:
                    def score(e):
                        return (2 if not (mask >> e & 1) else 1) * (hi[e]-lo[e]) / (hi[e]+lo[e])
                indices = sorted(range(len(box)), key=score, reverse=True)
                e = next(i for i in indices if lo[i] < hi[i])
                q = refs[0].distances[e]
                if contains_ref:
                    # Cut off the farther side first. The middle branch can
                    # reach the rigidity ball without solving energy SDPs.
                    target = q + (F(1, 32) if hi[e]-q >= q-lo[e] else -F(1, 32))
                    cut = F(float(target))
                else:
                    cut = F(float((lo[e]+hi[e])/2))
                if not lo[e] < cut < hi[e]:
                    e, cut = loc._split(box)
                left, right = loc._child_boxes(box, e, cut)
                children = next_id, next_id+1
                nodes.append(CertNode(node_id, "split", children, e, cut).to_json())
                ordered = sorted(zip(children, (left, right), strict=True),
                                 key=lambda child: sum(max(a-q, q-b, F(0))**2 for (a, b), q in
                                                       zip(child[1], refs[0].distances, strict=True)),
                                 reverse=True)
                pending.extend(ordered)
                next_id += 2
            if len(nodes) % 5 == 0:
                progress = {"radius": payload["R_max"], "nodes": nodes, "receipt_keys": sorted(receipts),
                            "pending": [[i, [[str(a), str(b)] for a, b in box]]
                                        for i, box in pending], "next_id": next_id}
                write_compressed_json(checkpoint, progress)
                print(f"localization nodes={len(nodes)} receipts={len(receipts)} open={len(pending)} "
                      f"solves={solved} wall_seconds={monotonic()-started:.1f}", flush=True)
    tree = {"archive": CertArchiveSpec("localization", 0, len(nodes)).to_json(),
            "nodes": nodes, "receipts": receipts, "rigidity": payload, "reference_orbits_ordered": 1,
            "ordered_representatives": [list(refs[0].action)]}
    write_archive(path, lambda stream: loc.write_localization_tree(tree, stream))
    print(f"localization leaves={len(receipts)} open=0", flush=True)


def force_proposals(potential, lower, a, b, cutoff, depths):
    """Fit exact-replay proposals on triangles sampled in axial depth."""
    import numpy as np
    from scipy.optimize import OptimizeWarning, linprog
    from warnings import catch_warnings, filterwarnings
    from ..core import separation as sep

    radial = np.linspace(float(a), float(b), 5)[:, None, None]
    center = radial**-6
    uniform = np.linspace(0, 1, 129)[None, :, None]
    cache = {}

    def samples(kind):
        if kind in cache:
            return cache[kind]
        regular, lo, hi = kind
        pieces = [(lo, hi, True)] if not regular else [(-F(1, 2), cutoff, True), (-F(1, 2), F(3), False)]
        arrays = []
        for lo, hi, repulsive in pieces:
            hi = min(hi if hi is not None else 3, 1/a if repulsive else 3)
            if hi < lo:
                continue
            depth = np.linspace(float(lo), float(hi), 131)[None, None, :]
            xlo, xhi = np.maximum(1, depth), np.minimum(3, 1/radial)
            if not repulsive:
                xlo, xhi = np.maximum(xlo, 1/radial), 3
            x = xlo + uniform * np.maximum(0, xhi-xlo)
            z = np.sqrt(x*x + 1 + 2*depth)
            u, v = (radial*x)**-6, (radial*z)**-6
            f0, f1, f2 = center*(center-1), u*(u-1), v*(v-1)
            e0, e1, e2 = center*(center-2), u*(u-2), v*(v-2)
            fa, fb = f0/6 - depth*f1/x**2, f0/6 + (1+depth)*f2/z**2
            valid = np.broadcast_to(xhi >= xlo, u.shape)
            arrays.append(tuple(np.broadcast_to(term, u.shape)[valid]
                                for term in (e0/6+e1+e2, f0/6+f1+f2, e1+e2, f1+f2, fa, fb)))
        result = tuple(np.concatenate(col) for col in zip(*arrays, strict=True))
        cache[kind] = result
        return result

    records = []
    for case in sep._force_case_records(8, cutoff, depths):
        left, right, dl, dr = case
        if (left and a * dl[0] > 1) or (right and a * dr[0] > 1):
            records.append(None)
            continue
        diameter = a * (1 + dl[0] + dr[0]) if right else F(0)
        profiles = sep._case_profiles(8, *case, (0, 1), cutoff)
        best = None
        for shift in (0, 1, 2, 3):
            scale = F((2+shift)**2, 4*(1+shift))
            bg = sep._scaled_background(potential, 8, lower, diameter, F(shift))
            objective = [0, 0, float(bg - scale*lower[7]), *(-count for _, _, count in profiles)]
            sources = []
            for i, (kind, orientations, _) in enumerate(profiles):
                base, virial, energy, pair_virial, fa, fb = samples(kind)
                if not len(base):
                    return None
                for weights in orientations:
                    f, g = (fa, fb) if weights == (0, 1) else (fb, fa)
                    sources.append((i, base+shift*virial, f, g, -(energy+shift*pair_virial)/2))
            rates = (2., 2., .3)
            rows, rhs, seen = [], [], set()
            for _ in range(48):
                added = False
                for j, (i, e, f, g, h) in enumerate(sources):
                    k = int(np.argmin(e+rates[0]*f+rates[1]*g+rates[2]*h))
                    if (j, k) in seen:
                        continue
                    seen.add((j, k))
                    row = [-f[k], -g[k], -h[k], *([0.] * len(profiles))]
                    row[3+i] = 1.
                    rows.append(row)
                    rhs.append(e[k])
                    added = True
                if not added:
                    break
                with catch_warnings():
                    filterwarnings("ignore", message="Unrecognized options detected", category=OptimizeWarning)
                    fit = linprog(objective, A_ub=rows, b_ub=rhs, method="highs", options={"threads": 1},
                                  bounds=[(-24, 24), (-24, 24), (0, 1),
                                          *([(None, None)] * len(profiles))])
                if not fit.success:
                    break
                rates = fit.x[:3]
            if fit.success:
                value = float(bg)-fit.fun
                if best is None or value > best[0]:
                    best = value, shift, fit.x
        if best is None or best[0] <= float(UPPER):
            return None
        value, shift, fit = best
        allowance = (value-float(UPPER)) / 10
        records.append({
            "rates": [str(shift), *(str(F(round(float(x)*65536), 65536)) for x in fit[:3])],
            "thresholds": [str(F(int(np.floor((float(x)-allowance)*65536)), 65536)) for x in fit[3:]],
        })
    return records


def extend_separation(instance, sep, lower):
    from ..core.potentials import LJSpec

    potential = LJSpec()
    cutoff = F(3, 5)
    depths = (cutoff, F(4, 5), F(1), F(6, 5))
    budget = 36000
    path = RESULTS / "extended_separation.json"
    a = max(F(i, 10000) for i in range(8200, 9000) if verifier.virial_separation(F(i, 10000), lower))
    saved = read_json(path) if path.exists() else {"virial_base": str(a), "sections": []}
    a = verifier.replay_extended_separation(instance, sep, lower) if path.exists() else a
    width = instance.r_min - a
    while a < instance.r_min:
        b = min(instance.r_min, a+width)
        started = monotonic()
        rows = force_proposals(potential, lower, a, b, cutoff, depths)
        passed = rows is not None and verifier.force_section(
            potential, lower, a, b, cutoff, depths, rows, budget=budget)
        print(f"short separation [{a}, {b}] proposal={rows is not None} exact={passed} "
              f"seconds={monotonic()-started:.2f}", flush=True)
        if passed:
            saved["sections"].append({"hi": str(b), "cutoff": str(cutoff), "depths": list(map(str, depths)),
                                      "records": rows, "budget": budget})
            write_json(path, saved)
            a, width = b, 2*width
        else:
            width /= 2
            require(width >= F(1, 10000), f"unresolved closest-pair interval above {a}")


def highs(model, seconds):
    """Propose a dual; the saved certificate uses the exact core row replay."""
    import numpy as np
    from scipy.optimize import OptimizeWarning, linprog
    from scipy.sparse import coo_matrix, hstack, vstack
    from warnings import catch_warnings, filterwarnings
    from ..core import relaxation_sdp as sdp

    bounds = sdp._interval_box(model)
    cost = np.zeros(len(bounds))
    for j, value in sdp.energy_objective(model).items():
        cost[j] = float(value)

    def matrix(rows):
        i, j, coefficients, limits, scales = [], [], [], [], []
        for k, row in enumerate(rows):
            scale = 1 / max(1., abs(float(row.rhs)), *(abs(float(v)) for v in row.terms.values()))
            for column, coefficient in row.terms.items():
                i.append(k)
                j.append(column)
                coefficients.append(float(coefficient) * scale)
            scales.append(scale)
            limits.append(float(row.rhs) * scale)
        return coo_matrix((coefficients, (i, j)), shape=(len(rows), len(cost))).tocsr(), limits, scales

    ub, limits, scales = matrix(model.inequalities)
    eq, fixed, eq_scales = matrix(model.equalities)
    variable_bounds = [tuple(map(float, bounds[i])) for i in range(len(cost))]

    def linprog_single(*args, **kwargs):
        return linprog(*args, **kwargs, method="highs", options={"time_limit": seconds, "threads": 1})

    def multipliers(duals, scales, positive):
        values = ((i, round(-dual * scale * sdp.UNIT))
                  for i, (dual, scale) in enumerate(zip(duals, scales, strict=True)))
        return [(i, value) for i, value in values if value and (not positive or value > 0)]

    with catch_warnings():
        filterwarnings("ignore", message="Unrecognized options detected", category=OptimizeWarning)
        result = linprog_single(cost, A_ub=ub, b_ub=limits, A_eq=eq, b_eq=fixed, bounds=variable_bounds)
        if result.status == 2:
            inequalities = vstack((ub, eq, -eq))
            matrix_with_slack = hstack((inequalities, -np.ones((inequalities.shape[0], 1)))).tocsc()
            phase = linprog_single(np.r_[np.zeros(len(cost)), 1.], A_ub=matrix_with_slack,
                                   b_ub=[*limits, *fixed, *(-np.asarray(fixed))],
                                   bounds=[*variable_bounds, (0, None)])
            if phase.success:
                linear, positive, negative = np.split(phase.ineqlin.marginals,
                                                      [len(limits), len(limits)+len(fixed)])
                cert = {"farkas": True, "factors": [], "linear": multipliers(linear, scales, True),
                        "equality": multipliers(positive-negative, eq_scales, False)}
                exact = sdp.certificate_bound(model, cert)
                if exact > 0:
                    return sdp.SolveResult("PrimalInfeasible", None, cert, exact, 0.)
    if not result.success:
        return sdp.SolveResult(str(result.status), None, None, None, 0.)

    cert = {"farkas": False, "factors": [],
            "linear": multipliers(result.ineqlin.marginals, scales, True),
            "equality": multipliers(result.eqlin.marginals, eq_scales, False)}
    exact = sdp.certificate_bound(model, cert)
    return sdp.SolveResult("Solved", tuple(result.x), cert, exact, 0.)


def construct_tables(instance, graphs, lower, seconds):
    from ..core import relaxation_sdp as sdp

    for size in SIZES:
        path = RESULTS / f"L{size}.json"
        if path.exists():
            continue
        certificates = {}
        child = replace(instance, n=size, is_stationary=False)
        masks = verifier.inherited_graphs(graphs, size)
        for mask in masks:
            model = sdp.make_model(child, mask, is_stationary=False, sdp=False)
            result = highs(model, seconds)
            if verifier.table_value(model, result.certificate, lower[size]) is not None:
                certificates[str(mask)] = result.certificate
        write_json(path, certificates)
        print(f"L{size} nonstationary rows={len(masks)} improved={len(certificates)}", flush=True)


def cap_worker(task):
    instance, lower, size, mask, targets = task
    low, high = -1, len(targets)
    while high-low > 1:
        i = (low+high)//2
        if verifier.empty_fragment(instance, lower, size, mask, targets[i]):
            low = i
        else:
            high = i
    return size, mask, None if low == -1 else targets[low]


def capped_subclusters(instance, graphs, candidate, lower, deletions, workers):
    path = RESULTS / "subcluster_caps.json"
    if path.exists():
        return read_json(path)["exclusions"]
    archived = {int(path.name.split(".")[0]) for path in (RESULTS / "exclusion").glob("*.json.gz")}
    covered = archived | set(map(int, deletions))
    targets = {}
    for graph in graphs:
        mask = graph.mask
        if mask == candidate or mask in covered:
            continue
        for size, code, keep in verifier.induced(8, mask, SIZES):
            ceiling = verifier.deletion_ceiling(8, mask, code, len(keep))
            targets.setdefault((size, code), set()).add(ceiling)
    jobs = ((instance, lower, size, mask, sorted(values)) for (size, mask), values in targets.items())
    with ProcessPoolExecutor(workers) as pool:
        table = {(size, mask): upper for size, mask, upper in pool.map(cap_worker, jobs, chunksize=4)
                 if upper is not None}
    records = verifier.cap_exclusions((g.mask for g in graphs), candidate, table, covered)
    write_json(path, {"table": [[size, mask, str(upper)] for (size, mask), upper in sorted(table.items())],
                      "exclusions": records})
    print(f"subcluster cap bounds={len(table)} exclusions={len(records)}", flush=True)
    return records


def gram_probe(model, primal, folder, mask):
    import numpy as np
    from scipy.optimize import minimize
    from ..core.census import edges

    if primal is None:
        return
    n = model.instance.n
    distances = np.zeros((n, n))
    for (i, j), col in zip(edges(n), model.variables["s"], strict=True):
        distances[i, j] = distances[j, i] = primal[col]
    center = np.eye(n) - np.ones((n, n)) / n
    gram = -(center @ distances @ center) / 2
    values, vectors = np.linalg.eigh(gram)
    points = vectors[:, -2:] * np.sqrt(np.maximum(0, values[-2:]))
    ii, jj = zip(*edges(n))
    ii, jj = np.asarray(ii), np.asarray(jj)

    def energy(flat):
        y = flat.reshape(n, 2)
        diff = y[ii] - y[jj]
        q = np.maximum(np.sum(diff**2, axis=1), 1e-10)
        u = q**-3
        grad = np.zeros_like(y)
        forces = (12 * u * (1 - u) / q)[:, None] * diff
        np.add.at(grad, ii, forces)
        np.add.at(grad, jj, -forces)
        return float(np.sum(u * (u - 2))), grad.ravel()

    fit = minimize(energy, points.ravel(), jac=True, method="L-BFGS-B",
                   options={"ftol": 1e-15, "gtol": 1e-9, "maxiter": 600})
    if isfinite(fit.fun):
        write_json(folder / f"{mask}.gram.json", {
            "gram_eigenvalues": values.tolist(), "energy": float(fit.fun),
            "coordinates": fit.x.reshape(n, 2).tolist(), "converged": bool(fit.success),
        })
        if fit.fun <= float(UPPER) - 1e-9:
            from ..core.localization import certify_witness
            from ..core.potentials import LJSpec

            proposal = tuple(tuple(F(str(value)) for value in p) for p in fit.x.reshape(n, 2))
            exact = certify_witness(proposal, LJSpec(), UPPER).bounds()[1]
            raise ValueError(f"Gram proposal for {mask} has exact witness upper bound {exact}")


def branch_and_bound_spectral(state, *, max_nodes, seconds_per_node, time_limit, spectral_rounds):
    """Advance a checkpoint, applying rank (spectral) cuts at every node, not just the root."""
    import heapq

    from ..core import branch_and_bound as branch, relaxation_sdp as sdp

    deadline = float("inf") if time_limit is None else monotonic() + time_limit
    processed = 0
    while state.frontier and processed < max_nodes and monotonic() < deadline:
        item = heapq.heappop(state.frontier)
        inherited, node_id, box, cuts, split = item
        processed += 1
        if branch._invalid_order(box, state.order):
            state.nodes[node_id] = {"node": branch.CertNode(node_id, "order_infeasible").to_json()}
            continue
        budget = min(seconds_per_node, deadline - monotonic())
        try:
            lower = inherited
            if split is None:
                if monotonic() >= deadline:
                    heapq.heappush(state.frontier, item)
                    break
                model, result, options = branch._solve_node(state, box, cuts, lp=False, order_rlt=True,
                                                             seconds=min(budget, deadline - monotonic()))
                leaf = branch._leaf(node_id, result, options, state.instance.U)
                for _ in range(spectral_rounds):
                    if leaf is not None or monotonic() >= deadline:
                        break
                    proposed = tuple(c for c in sdp.spectral_cuts(model, result.primal) if c not in cuts)
                    if not proposed:
                        break
                    cuts = tuple(cuts) + proposed
                    model, result, options = branch._solve_node(state, box, cuts, lp=False, order_rlt=True,
                                                                 seconds=min(budget, deadline - monotonic()))
                    leaf = branch._leaf(node_id, result, options, state.instance.U)
                if leaf is not None:
                    state.nodes[node_id] = leaf
                    continue
                if result.lower is not None:
                    lower = max(inherited, result.lower)
                split = branch.k_choose_split(model, result.primal)
                if split is None:
                    heapq.heappush(state.frontier, (lower, node_id, box, cuts, None))
                    break
                if node_id and state.frontier and lower > state.frontier[0][0]:
                    heapq.heappush(state.frontier, (lower, node_id, box, cuts, split))
                    continue
            e, cut = split
            ids = state.next_id, state.next_id + 1
            children = branch._children(box, e, cut)
            state.nodes[node_id] = {"node": branch.CertNode(node_id, "split", ids, e, cut).to_json()}
            state.next_id += 2
            for i, child in zip(ids, children):
                heapq.heappush(state.frontier, (lower, i, child, cuts, None))
        except BaseException:
            heapq.heappush(state.frontier, item)
            raise
    return state


def exclude(task):
    from ..core import branch_and_bound as branch, relaxation_sdp as sdp

    instance, mask, lower, tables, phase, nodes, seconds, reconsider, time_limit, spectral_rounds = task
    folder = RESULTS / "exclusion"
    checkpoint = RESULTS / "checkpoints" / f"{mask}.branch.gz"
    if any(folder.glob(f"{mask}.*.json*")):
        return mask, "archived", 0
    with verifier.graph_support(instance, mask, lower, tables):
        state = branch.SearchState.load(checkpoint) if phase == "branch_and_bound" and checkpoint.exists() else (
            branch.SearchState.start(instance, mask))
        require(state.instance == instance and state.mask == mask, "checkpoint graph mismatch")
        if phase == "branch_and_bound":
            previous_split, previous_solve = branch.k_choose_split, branch.solve
            if reconsider:
                # Pending proposed cuts can predate the current relaxation.
                state.frontier[:] = [(bound, node, box, cuts, None)
                                     for bound, node, box, cuts, _ in state.frontier]

            def choose_split(model, primal):
                if primal is not None:
                    distance = [primal[j] for j in model.variables["s"]]
                    packs = [(len(eligible), threshold, eligible)
                             for threshold, eligible in verifier.planar_chord_requirements(model)
                             if 1 <= len(eligible) <= 4 and all(distance[e] < threshold for e in eligible)]
                    for _, threshold, eligible in sorted(packs):
                        for e in sorted(eligible, key=lambda j: distance[j], reverse=True):
                            cut = branch._dyadic_between(*model.box[e], threshold)
                            if cut is not None:
                                return e, cut
                    # When the relaxation appreciably underestimates an
                    # individual pair, split its own squared distance.
                    pairs = []
                    for e, ((lo, hi), q, energy) in enumerate(zip(
                            model.box, distance, model.variables["eps"], strict=True)):
                        if lo == hi:
                            continue
                        q = min(float(hi), max(float(lo), q))
                        inverse = q**-3
                        gap = inverse * (inverse - 2) - primal[energy]
                        if gap > float(model.instance.tau):
                            pairs.append((gap, e, F(q)))
                    for _, e, q in sorted(pairs, reverse=True):
                        lo, hi = model.box[e]
                        margin = F(9, 50) * (hi - lo)
                        cut = branch._dyadic_between(lo, hi, min(hi-margin, max(lo+margin, q)))
                        if cut is not None:
                            return e, cut
                return previous_split(model, primal)

            def solve_or_empty_support(model, **kwargs):
                for index, row in enumerate(model.inequalities):
                    if not row.terms and row.rhs < 0:
                        certificate = {"farkas": True, "linear": [(index, sdp.UNIT)], "equality": [],
                                       "factors": [[] for _ in model.psd_cones]}
                        return sdp.SolveResult("analytic", None, certificate, -row.rhs, 0.)
                return previous_solve(model, **kwargs)

            branch.k_choose_split, branch.solve = choose_split, solve_or_empty_support
            try:
                if spectral_rounds > 0:
                    branch_and_bound_spectral(state, max_nodes=nodes, seconds_per_node=seconds,
                                              time_limit=time_limit, spectral_rounds=spectral_rounds)
                else:
                    branch.branch_and_bound(state, max_nodes=nodes, root_lp=False,
                                            seconds_per_node=seconds, time_limit=time_limit)
            except KeyboardInterrupt:
                state.save(checkpoint)
                raise
            finally:
                branch.k_choose_split, branch.solve = previous_split, previous_solve
            if state.frontier:
                state.save(checkpoint)
                return mask, "open", len(state.frontier)
        else:
            _, _, box, _, _ = state.frontier[0]
            conic = phase == "root_sdp"
            options = {"sdp": conic, "order_rlt": conic, "rank_cuts": ()}
            model = branch.make_model(instance, mask, box, is_stationary=True, order=state.order, **options)
            if any(not row.terms and row.rhs < 0 for row in model.inequalities):
                options = {"sdp": False, "order_rlt": False, "rank_cuts": ()}
                model = branch.make_model(instance, mask, box, is_stationary=True, order=state.order, **options)
                index = next(i for i, row in enumerate(model.inequalities) if not row.terms and row.rhs < 0)
                cert = {"farkas": True, "linear": [(index, sdp.UNIT)], "equality": [], "factors": []}
                result = sdp.SolveResult("analytic", None, cert, sdp.certificate_bound(model, cert), 0.)
            else:
                if conic:
                    slim = replace(model, psd_cones=model.psd_cones[:2])
                    result = sdp.solve(slim, seconds=seconds)
                    if branch._leaf(0, result, options, UPPER) is not None:
                        result = pad_psd_dual(model, result)
                    else:
                        result = sdp.solve(model, seconds=seconds)
                else:
                    result = highs(model, seconds)
            leaf = branch._leaf(0, result, options, UPPER)
            if conic:
                for _ in range(3):
                    if leaf is not None:
                        break
                    cuts = tuple(c for c in sdp.spectral_cuts(model, result.primal)
                                 if c not in options["rank_cuts"])
                    if not cuts:
                        break
                    options["rank_cuts"] += cuts
                    model = branch.make_model(instance, mask, box, is_stationary=True, order=state.order, **options)
                    result = sdp.solve(model, seconds=seconds)
                    leaf = branch._leaf(0, result, options, UPPER)
                if leaf is None and result.lower is not None and result.lower <= UPPER:
                    gram_probe(model, result.primal, RESULTS / "checkpoints", mask)
            if leaf is None:
                if conic and options["rank_cuts"] and not checkpoint.exists():
                    bound = state.frontier[0][0]
                    if result.lower is not None and result.certificate is not None:
                        bound = max(bound, result.lower)
                    state.frontier[0] = (bound, 0, box, options["rank_cuts"], None)
                    state.save(checkpoint)
                return mask, "open", 1
            state.frontier.clear()
            state.nodes[0] = leaf
            if result.status == "analytic":
                phase = "analytic"
        path = folder / f"{mask}.{phase}.json.gz"
        write_archive(path, lambda stream: branch.write_exclusion_tree(state, stream))
    return mask, phase, len(state.nodes)


def run_exclusions(instance, graphs, candidate, lower, tables, deletions, args):
    pending = [g.mask for g in graphs if g.mask != candidate and str(g.mask) not in deletions]
    pending.sort(key=lambda mask: (-mask.bit_count(), mask))
    pending = pending[args.start_graph:args.first_graphs]
    archived = {int(path.name.partition(".")[0]) for path in (RESULTS / "exclusion").glob("*.json.gz")}
    pending = [mask for mask in pending if mask not in archived]
    phases = ("root_lp", "root_sdp", "branch_and_bound") if args.phase == "full" else (args.phase,)
    with ProcessPoolExecutor(args.workers) as pool:
        for phase in phases:
            rounds = args.rounds if phase == "branch_and_bound" else 1
            chunksize = 1 if phase == "branch_and_bound" else 4
            for round_number in range(rounds):
                started = monotonic()
                reconsider = args.reconsider_pending and phase == "branch_and_bound" and round_number == 0
                jobs = ((instance, mask, lower, tables, phase, args.nodes, args.seconds, reconsider,
                         args.time_limit, args.spectral_rounds) for mask in pending)
                remaining = []
                for number, (mask, status, progress) in enumerate(pool.map(exclude, jobs, chunksize=chunksize), 1):
                    if status == "open":
                        remaining.append(mask)
                    if phase == "branch_and_bound" and status != "archived":
                        label = "frontier" if status == "open" else "nodes"
                        print(f"{phase} graph={mask} status={status} {label}={progress}", flush=True)
                    if number % 100 == 0:
                        print(f"{phase} processed={number}/{len(pending)} open={len(remaining)}", flush=True)
                pending = remaining
                print(f"{phase} remaining={len(pending)} wall={monotonic() - started:.2f}s", flush=True)
                if not pending:
                    break
    return pending


def finish(instance, separation, lower, graphs, candidate, workers):
    require(verifier.replay_extended_separation(instance, separation, lower) >= instance.r_min,
            "short-root separation is incomplete")
    require((RESULTS / "localization.json.gz").exists(), "candidate localization is incomplete")
    require(all((RESULTS / f"{prefix}L{k}.json").exists() for k in SIZES for prefix in ("", "compact_")),
            "nonstationary subcluster records are incomplete")
    files = verifier.inventory()
    excluded = {int(path.name.split(".")[0]) for name, path in files.items() if name.startswith("exclusion/")}
    excluded.update(map(int, read_json(RESULTS / "subcluster_deletions.json")))
    cap_path = RESULTS / "subcluster_caps.json"
    if cap_path.exists():
        excluded.update(map(int, read_json(cap_path)["exclusions"]))
    pending = {g.mask for g in graphs if g.mask != candidate} - excluded
    require(not pending, f"noncandidate graph exclusions still open: {len(pending)}")
    hashes = verifier.base.hash_inventory(files)
    write_json(RESULTS / verifier.base.MANIFEST, {"algorithm": "sha256", "archives": hashes})
    subprocess.run([sys.executable, "-B", "-S", "-m", verifier.__name__, "--workers", str(workers)],
                   check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", choices=("prepare", "separation", "rigidity", "tables", "compact_tables",
                                            "subcluster_caps", "root_lp", "root_sdp",
                                            "branch_and_bound", "localize", "replay", "full"), default="full")
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--seconds", type=float, default=3)
    parser.add_argument("--nodes", type=int, default=48)
    parser.add_argument("--time-limit", type=float, default=90,
                        help="per-graph branch-and-bound wall-clock cap in seconds")
    parser.add_argument("--spectral-rounds", type=int, default=0,
                        help="apply rank (spectral) cuts at every node (0 keeps root-only cuts)")
    parser.add_argument("--rounds", type=int, default=20)
    parser.add_argument("--reconsider-pending", action="store_true",
                        help="recompute stored split proposals on the first branch-and-bound round")
    parser.add_argument("--localization-nodes", type=int, default=10000)
    parser.add_argument("--first-graphs", type=int)
    parser.add_argument("--start-graph", type=int, default=0)
    args = parser.parse_args()
    require(min(args.seconds, args.nodes, args.time_limit, args.rounds, args.localization_nodes) > 0,
            "invalid search budget")
    require(args.start_graph >= 0 and (args.first_graphs is None or args.first_graphs > args.start_graph),
            "invalid graph slice")
    require((args.start_graph == 0 and args.first_graphs is None)
            or args.phase in ("root_lp", "root_sdp", "branch_and_bound"),
            "graph slice requires an exclusion pass")
    require(not args.reconsider_pending or args.phase in ("branch_and_bound", "full"),
            "pending split proposals are only used by branch-and-bound")
    configure_process(1.125)
    for folder in (RESULTS / "exclusion", RESULTS / "checkpoints"):
        folder.mkdir(parents=True, exist_ok=True)
    if not (RESULTS / "setup.json").exists():
        prepare()
    if args.phase == "prepare":
        return
    instance, separation, lower, ceilings, graphs, candidate, points = verifier.read_setup()
    if args.phase == "replay":
        finish(instance, separation, lower, graphs, candidate, args.workers)
        return
    if args.phase == "separation":
        extend_separation(instance, separation, lower)
        return
    if args.phase == "full" and verifier.replay_extended_separation(instance, separation, lower) < instance.r_min:
        extend_separation(instance, separation, lower)
    if args.phase in ("compact_tables", "full"):
        compact = verifier.compact_tables(lower, ceilings, proposal=lambda model: highs(model, args.seconds))
        print(f"compact nonstationary censuses {compact}", flush=True)
        if args.phase == "compact_tables":
            return
    if args.phase in ("rigidity", "localize", "full"):
        if not (RESULTS / "rigidity.json").exists():
            rigidity(points)
        if args.phase == "rigidity":
            return
        if args.phase == "localize":
            localize(instance, candidate, lower, args.localization_nodes, args.seconds)
            return
    construct_tables(instance, graphs, lower, args.seconds)
    tables = verifier.read_tables(instance, graphs, lower)
    exclusions = verifier.deletion_records(graphs, candidate, lower, tables)
    write_json(RESULTS / "subcluster_deletions.json", exclusions)
    print(f"subcluster deletion exclusions={len(exclusions)}", flush=True)
    if args.phase == "tables":
        return
    if args.phase == "subcluster_caps":
        capped_subclusters(instance, graphs, candidate, lower, exclusions, args.workers)
        return
    if args.phase == "full" and not (RESULTS / "subcluster_caps.json").exists():
        capped_subclusters(instance, graphs, candidate, lower, exclusions, args.workers)
    if (RESULTS / "subcluster_caps.json").exists():
        exclusions |= read_json(RESULTS / "subcluster_caps.json")["exclusions"]
    run_exclusions(instance, graphs, candidate, lower, tables, exclusions, args)
    if args.phase == "full":
        localize(instance, candidate, lower, args.localization_nodes, args.seconds)
        finish(instance, separation, lower, graphs, candidate, args.workers)


if __name__ == "__main__":
    main()
