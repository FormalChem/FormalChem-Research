"""Replay the Morse octamer proof in a fresh, solver-free Python subprocess."""

import argparse
from collections import Counter
from contextlib import contextmanager
import fcntl
from fractions import Fraction as F
from hashlib import sha256
from functools import partial
from itertools import combinations
import math
import os
from pathlib import Path
from resource import RLIMIT_AS, RUSAGE_SELF, getrlimit, getrusage, setrlimit
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic, sleep
import json
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results_m8_rho6"
MANIFEST = RESULTS / "sha256_manifest.json"
REPORT = RESULTS / "master_morse8_rho6_report.json"
PROGRESS = RESULTS / "progress_morse8_rho6_report.json"
PROGRESS_MANIFEST = RESULTS / "sha256_progress_manifest.json"
THREADS = dict.fromkeys(("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                         "RAYON_NUM_THREADS"), "1")


@contextmanager
def computation_phase(*, replaying, slots=1):
    """Hold one phase and its CPU slots until the CLI operation finishes."""
    if slots not in (1,2,3):
        raise ValueError("invalid Morse octamer CPU slot count")
    RESULTS.mkdir(exist_ok=True)
    with (RESULTS/".computation.lock").open("a+b") as lock:
        own,other = (1,2) if replaying else (2,1)
        # Byte 0 serializes admission. A running process needs no lock to exit.
        fcntl.lockf(lock,fcntl.LOCK_EX,1,0)
        fcntl.lockf(lock,fcntl.LOCK_EX,1,other)
        fcntl.lockf(lock,fcntl.LOCK_SH,1,own)
        fcntl.lockf(lock,fcntl.LOCK_UN,1,other)
        held = set()
        while len(held)<slots:
            for token in range(3,6):
                if token in held:
                    continue
                try:
                    fcntl.lockf(lock,fcntl.LOCK_EX|fcntl.LOCK_NB,1,token)
                except (BlockingIOError,PermissionError):
                    continue
                held.add(token)
                if len(held)==slots:
                    break
            if len(held)<slots:
                sleep(.25)
        fcntl.lockf(lock,fcntl.LOCK_UN,1,0)
        yield


class NoClarabel:
    def find_spec(self, fullname, path=None, target=None):
        if fullname.partition(".")[0] in {"clarabel","cvxopt","dsdp","scs"}:
            raise ImportError(f"{fullname} is forbidden during exact replay")


def write_report(path, report):
    with TemporaryDirectory(dir=RESULTS) as directory:
        stage = Path(directory) / path.name
        stage.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        os.replace(stage, path)


def replay_setup(run, setup):
    from Conjectures.MorseAnd2DLJ.m8_engine.core.separation import replay_separation

    require = run.require
    require(setup["U_8"] == str(run.UPPER) and setup["tau"] == str(run.TAU),
            "unexpected energy or weak-edge threshold")
    require(setup["prior_bounds"] == {str(k): str(v) for k, v in run.LOWER.items()},
            "unexpected base ladder")
    points, candidate = setup["witness"], setup["candidate"]
    require(len(points) == run.N and all(len(point) == run.D for point in points),
            "witness must contain eight three-dimensional coordinates")
    for point in points:
        for value in point:
            require((F(value) * (1 << 60)).denominator == 1,
                    "witness coordinate is not on the 60-bit dyadic grid")
    energy = run.loc.certify_witness(points, run.POTENTIAL, run.UPPER)
    require(setup["witness_energy"] == list(map(str, energy.bounds())),
            "witness energy differs from interval replay")
    require(run.base.witness_mask(points, run.POTENTIAL, run.TAU) == candidate
            and run.census.canonical(run.N, candidate)[0] == candidate,
            "candidate graph differs from the witness")
    require((points, candidate) == run.witness_from_survey(),
            "witness differs from the canonical dyadic survey conversion")

    # The Morse potential has a continuous extension to collisions. The strict
    # energy budget excludes those points from the compact anchored sublevel.
    collision_energy = run.POTENTIAL._radial_energy(run.Interval.rational(0)).bounds()[0]
    require(collision_energy - (math.comb(run.N, 2) - 1) > run.UPPER,
            "energy budget does not exclude collisions")
    separation = run.base.read_separation(setup["separation"])
    replay_separation(run.D, run.N, run.POTENTIAL, run.UPPER, run.LOWER, run.TAU, separation)
    instance = run.instance_from_setup(setup)
    limit = run.base.weak_edge_limit(run.N, run.UPPER, run.TAU)
    require(setup["weak_edge_limit"] == limit, "incorrect weak-edge cap")
    graphs = tuple(run.census.Graph(*row) for row in setup["census"])
    mass = run.census.verify_census(run.N, limit, graphs)
    require(graphs == run.census.burnside_census(run.N, limit), "Burnside census differs")
    survivors, deletions = run.census.filter_by_deletion(run.N, graphs, run.TAU,
                                                       run.UPPER, run.LOWER)
    masks = tuple(graph.mask for graph in survivors)
    require(setup["base_deletions"] == run.base.deletion_json(deletions)
            and masks == run.survivor_masks(setup) and candidate in masks,
            "census deletion differs from exact replay")
    require((len(graphs), len(masks)) == (838, 507), "unexpected Morse octamer census size")
    return instance, masks, {"burnside_mass": list(mass), "raw_graphs": len(graphs),
                             "base_deletions": len(deletions), "surviving_graphs": len(masks)}


def replay_subclusters(run, instance, masks, path, audit):
    expected = {(size, code) for size, codes in run.fragment_masks(masks).items() for code in codes}
    bounds = {}
    improvements = Counter()
    for row in run.read_json(path):
        size, mask = row["size"], row["mask"]
        require = run.require
        require((size, mask) in expected and (size, mask) not in bounds and type(row["conic"]) is bool,
                "invalid induced graph table entry")
        value = max(run.LOWER[size], -math.comb(size, 2) + (1 - run.TAU) * mask.bit_count())
        if row["certificate"] is not None:
            model = run.subcluster_model(instance, size, mask, row["conic"])
            checked = run.subcluster_value(model, row["certificate"], replay=True)
            require(checked is None or checked > value, "subcluster certificate gives no improvement")
            value = checked
            improvements[size] += 1
            if audit is not None:
                audit(model)
        require(row["lower"] == (None if value is None else str(value)),
                "subcluster bound differs from exact model replay")
        bounds[size, mask] = value
    run.require(set(bounds) == expected, "subcluster table omits an induced graph")
    return bounds, {"graphs_by_size": dict(Counter(size for size, _ in sorted(bounds))),
                    "improved_by_size": dict(sorted(improvements.items())),
                    "nonstationary": True, "failures": 0}


def replay_caps(run, instance, masks, candidate, base_deletions, path, audit):
    archive = run.read_json(path)
    allowed = {(size, code, run.fragment_ceiling(mask, code, edges))
               for mask in masks if mask != candidate and str(mask) not in base_deletions
               for size, code, edges in run.induced(run.N, mask, run.SIZES)}
    seen = set()
    for row in archive["proofs"]:
        size, code, ceiling = row["size"], row["mask"], F(row["ceiling"])
        job = size, code, ceiling
        run.require(job in allowed and job not in seen, "invalid capped fragment request")
        seen.add(job)
        model = run.capped_fragment_model(instance, size, code, ceiling)
        receipt = row["certificate"]
        if model is None:
            run.require(receipt is None, "unexpected dual on empty capped support")
        else:
            run.require(receipt is not None, "missing capped fragment dual")
            value = run.sdp.replay_certificate(model, receipt)
            run.require(receipt["farkas"] or value > ceiling, "capped fragment remains open")
            audit(model)
    result = run.capped_exclusions(masks, candidate, base_deletions, archive["proofs"])
    run.require(archive["exclusions"] == result, "capped fragment deletion differs from exact replay")
    return result, {"proofs": len(seen), "exclusions": len(result), "nonstationary": True}


def verify_point_group(run, root, rigidity):
    local = rigidity["krawczyk"]
    replay = run.loc._replay_krawczyk(local, run.POTENTIAL)
    actions = run.loc._ordered_actions(run.replace(root, order=()), run.POTENTIAL, replay)
    graph_order = run.census.canonical(run.N, root.weak_mask)[1]
    run.require(graph_order == 2 and len(actions) == 1,
                "stationary reference does not have the expected two symmetries")
    gauge, _, critical, _ = replay
    points = gauge.points(critical)
    edges = run.census.edges(run.N)
    index = {edge: i for i, edge in enumerate(edges)}
    action = next(action for action in run.census.automorphisms(run.N, root.weak_mask)
                  if action != tuple(range(len(edges))))
    fixed = [i for i in range(run.N) if set.intersection(*(
        set(edges[action[e]]) for e, edge in enumerate(edges) if i in edge)) == {i}]
    reflection = False
    for a, b, c in combinations(fixed, 3):
        x = tuple(u - v for u, v in zip(points[b], points[a], strict=True))
        y = tuple(u - v for u, v in zip(points[c], points[a], strict=True))
        reflection |= any(v.lo > 0 or v.hi < 0 for v in run.loc._cross(x, y))
    run.require(reflection, "nonidentity isometry has no certified plane of fixed points")

    # The cap is attached to one triangular face of the pentagonal bipyramid.
    cap, apices, ring = 0, (6, 7), (1, 2, 4, 5, 3)
    faces = {(apex, ring[j - 1], ring[j]) for apex in apices for j in range(5)}
    required = {tuple(sorted(pair)) for face in faces for pair in combinations(face, 2)}
    strong = {edge for i, edge in enumerate(edges) if not root.weak_mask >> i & 1}
    cap_neighbors = {j for i, j in strong if i == cap}
    run.require(required <= strong and any(cap_neighbors == set(face) for face in faces),
                "reference graph does not contain the stated capped bipyramid")
    run.require(all(run.POTENTIAL.energy_interval(run.loc._q(points)[index[edge]]).hi
                    < -run.TAU * (1 << local["bits"]) for edge in required),
                "bipyramid bond differs from the exact reference")
    return {"point_group": "Cs", "symmetry_order": 2, "cap": cap,
            "bipyramid_apices": list(apices), "bipyramid_ring": list(ring)}


def replay_localization(run, instance, setup, rigidity, path, audit):
    from verify_morse_base import read_packed_localization

    tree = read_packed_localization(path)
    extended = tree["rigidity"]
    run.require(extended["krawczyk"] == rigidity["krawczyk"]
                and F(extended["R_max"]) >= F(rigidity["R_max"]),
                "localization rigidity changes the certified stationary reference")
    root = run.candidate_root(instance, setup["candidate"], setup["witness"])
    with patch.object(run,"ARCHIVES",path.parent):
        summary = run.loc.verify_localization_tree(
            root, run.POTENTIAL, tree, force_rows=run.sdp, model_for_box=run.candidate_model,
            replay=partial(run.replay_candidate_dual, audit=audit))
    run.require(summary.reference_orbits_ordered == 1 and summary.localized_leaves > 0
                and summary.rigidity is not None, "localization does not prove one orbit")
    geometry = verify_point_group(run, root, rigidity)
    local_energy = run.base.critical_energy(rigidity["krawczyk"], run.POTENTIAL).bounds()
    run.require(str(local_energy[1]) == rigidity["krawczyk"]["energy_upper"]
                and local_energy[1] < run.UPPER, "stationary energy enclosure differs")
    leaves = Counter(row["closure"] for row in tree["receipts"].values())
    run.require(sum(leaves.values()) == summary.localized_leaves + summary.excluded_leaves,
                "localization leaf inventory differs")
    return {**geometry, "energy": list(map(str, local_energy)),
            "R_max": extended["R_max"],
            "reference_orbits_ordered": summary.reference_orbits_ordered,
            "nodes": len(tree["nodes"]), "leaves": sum(leaves.values()),
            "localized_leaves": summary.localized_leaves, "excluded_leaves": summary.excluded_leaves,
            "leaf_types": dict(leaves), "open_leaves": 0, "failures": 0}


def replay_localization_prefix(run, instance, setup, rigidity, directory=None, verified_files=None):
    if directory is None:
        directory = run.CHECKPOINTS / "localization"
    context = directory / "premises.json.gz"
    if not context.is_file():
        return None
    root = run.candidate_root(instance, setup["candidate"], setup["witness"])
    expected = {"instance": run.branch._instance_json(instance), "mask": root.weak_mask,
                "order": [list(pair) for pair in root.order], "rigidity": rigidity}
    run.require(run.read_json(context) == expected,
                "candidate journal premise differs")
    extended = run.read_json(run.RIGIDITY_EXTENSION) if run.RIGIDITY_EXTENSION.is_file() else rigidity
    run.require(extended["krawczyk"] == rigidity["krawczyk"]
                and F(extended["R_max"]) >= F(rigidity["R_max"]),
                "candidate journal extension changes the stationary reference")
    _, refs, local = run.loc._root_references(root, extended, run.POTENTIAL)
    run.require(len(refs) == 1, "multiple ordered reference orbits")
    paths = {int(path.name.removesuffix(".json.gz")): path for path in directory.glob("[0-9]*.json.gz")}
    if verified_files is not None:
        for name,digest in verified_files.items():
            source = directory/name
            run.require(source.parent==directory and source.is_file() and
                        sha256(source.read_bytes()).hexdigest()==digest, "verified candidate prefix changed")
    pending = [(0, root.box)]
    visited, closures = set(), Counter()
    open_leaves = 0
    leaf_types = {"excluded_energy": "dual", "excluded_farkas": "farkas",
                  "order_infeasible": "order_infeasible", "excluded_distance": "dual"}
    while pending:
        node_id, inherited = pending.pop()
        run.require(node_id not in visited, "repeated candidate journal node")
        visited.add(node_id)
        if node_id not in paths:
            open_leaves += 1
            continue
        record = run.read_json(paths[node_id])
        node = run.CertNode.from_json(record["node"])
        run.require(node.node_id == node_id, "candidate journal node ID differs")
        box = run.loc._clip_order(inherited, root.order)
        if node.kind == "split":
            run.require(box is not None and node.certificate is None and "receipt" not in record
                        and node.children[1] > node.children[0] > node_id,
                        "invalid candidate journal split")
            children = run.loc._child_boxes(box, node.split_edge, node.split_value)
            pending.extend(zip(node.children, children, strict=True))
            continue
        receipt = record["receipt"]
        reported = receipt["closure"], receipt["representative"]
        if verified_files is not None and paths[node_id].name in verified_files:
            replayed = reported
        elif "objective" in receipt:
            kind = receipt["objective"]
            run.require(box is not None and reported[1] == 0, "invalid candidate journal objective")
            objective = run.loc._objective(root, box, refs, kind, 0, run.candidate_model, run.sdp)
            checked = run.replay_candidate_dual(kind, objective, receipt["proof"])
            run.require(receipt["lower"] == (None if checked is None else str(checked)),
                        "candidate journal bound differs")
            closure = run.loc._objective_leaf(kind, checked, instance.U, F(extended["D_max"]),
                                              run.loc._gram_cutoff(extended))
            replayed = closure, 0
        else:
            replayed = run.loc._analytic_leaf(root, box, run.POTENTIAL, refs, local, F(extended["D_max"]))
            if replayed != reported and extended != rigidity:
                replayed = run.loc._analytic_leaf(root, box, run.POTENTIAL, refs, local, F(rigidity["D_max"]))
        run.require(replayed == reported and reported[0] is not None
                    and node.kind == leaf_types.get(reported[0], "localized")
                    and node.certificate == str(node_id), "candidate journal leaf differs")
        closures[reported[0]] += 1
    run.require(set(paths) <= visited, "unreachable candidate journal records")
    localized = sum(closures[key] for key in ("krawczyk", "rigidity_ball", "gram_ball"))
    return {**verify_point_group(run, root, rigidity), "reference_orbits_ordered": len(refs),
            "R_max": extended["R_max"],
            "energy": list(map(str, run.base.critical_energy(rigidity["krawczyk"], run.POTENTIAL).bounds())),
            "nodes": len(paths), "leaves": sum(closures.values()), "localized_leaves": localized,
            "excluded_leaves": sum(closures.values()) - localized, "open_leaves": open_leaves,
            "leaf_types": dict(closures)}


def colored_orbit_audit(run,inst,graph,outer):
    from random import Random
    mask = graph.mask
    rng=Random(86000+mask)
    group=graph.group()
    pairs=run.base.census.edges(inst.n)
    box=run.colored_support(outer)
    require=run.base.require
    require(all(all(box[e]==box[p[e]] and (mask>>e&1)==(mask>>p[e]&1) for e in range(graph.m))
                for p in group),"incompatible colored orbit")
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    def value(poly,x):
        return sum(c*math.prod(x[e]**((m>>(3*e))&7) for e in range(graph.m) if (m>>(3*e))&7)
                   for m,c in poly.items())
    for _ in range(16):
        points=[[F(rng.randrange(-128,129),128) for _ in range(3)] for _ in range(inst.n)]
        vectors=[[s-t for s,t in zip(points[i],points[j])] for i,j in pairs]
        q=[dot(v,v) for v in vectors]
        x=[(v-a)/(b-a) for v,(a,b) in zip(q,box)]
        if graph.face_sign is not None:
            face,guests = graph.marked_face or ((0,1,2),(3,4))
            a,b,c = face
            ab,ac = ([u-v for u,v in zip(points[k],points[a])] for k in (b,c))
            normal = [ab[(i+1)%3]*ac[(i+2)%3]-ab[(i+2)%3]*ac[(i+1)%3] for i in range(3)]
            h,j = (dot(normal,[u-v for u,v in zip(points[k],points[a])]) for k in guests)
            require(value(graph.signed_volume_product(box),x)==graph.face_sign*8*4096**3*h*j,
                    "mixed signed volume differs from Cartesian evaluation")
        elif graph.marked_face is not None and len(graph.marked_face)==3:
            face,positive,negative = graph.marked_face
            a,b,c = face
            ab,ac = ([u-v for u,v in zip(points[k],points[a])] for k in (b,c))
            normal = [ab[(i+1)%3]*ac[(i+2)%3]-ab[(i+2)%3]*ac[(i+1)%3] for i in range(3)]
            heights = {k:dot(normal,[u-v for u,v in zip(points[k],points[a])]) for k in (*positive,*negative)}
            for (i,j),poly in graph.height_volume_products(box).items():
                s = 1 if (i in positive)==(j in positive) else -1
                require(value(poly,x)==s*8*4096**3*heights[i]*heights[j],"joint height product differs")
        i,j=rng.randrange(graph.m),rng.randrange(graph.m)
        d=dot(vectors[i],vectors[j])
        norm=q[i]*q[j]
        for kind,target in (("tensor",3*d*d-norm),("harmonic4",35*d**4-30*d*d*norm+3*norm**2)):
            require(value(graph.harmonic_kernel(box,kind,i,j),x)==target*graph.harmonic_scaling(kind),
                    "colored harmonic identity differs from Cartesian evaluation")
        # Check nonnegativity of random Gram forms independently in Cartesian
        # coordinates. The vectors are formed before any averaging over labels.
        selected=rng.sample(range(graph.m),4)
        weights=[F(rng.randrange(-8,9),4) for _ in selected]
        harmonic=[F(0),F(0)]
        for e,u in zip(selected,weights):
            for f,v in zip(selected,weights):
                d=dot(vectors[e],vectors[f])
                n=q[e]*q[f]
                harmonic[0]+=u*v*(3*d*d-n)
                harmonic[1]+=u*v*(35*d**4-30*d*d*n+3*n*n)
        require(min(harmonic)>=0,"physical harmonic Gram has a negative quadratic form")
        a,b=rng.randrange(inst.n),rng.randrange(inst.n)
        mean=[sum(col)/inst.n for col in zip(*points)]
        centered=dot([v-m for v,m in zip(points[a],mean)],[v-m for v,m in zip(points[b],mean)])
        require(value(graph.harmonic_kernel(box,"center",a,b),x)==centered*graph.harmonic_scaling("center"),
                "colored centered Gram differs")
        rows=tuple(sorted(rng.sample(range(1,inst.n),4)))
        cols=tuple(sorted(rng.sample(range(1,inst.n),4)))
        require(value(graph.colored_minor(box,rows,cols),x)==0,"colored Gram minor differs")
        h=rng.choice(group)
        require(Counter((p[i],p[j]) for p in group)==
                Counter((p[h[i]],p[h[j]]) for p in group),"colored orbit average differs")
    return dict(configurations=16,automorphisms=len(group),harmonic_gram_forms=32,violations=0)



def replay_moment(run, inst, mask, path, short_cut, excluding, fragment_bounds=None, audit=None):
    row = run.read_json(path)
    run.require(row["size"] == inst.n and row["mask"] == mask and short_cut is not None,
                "moment archive instance or certified separation differs")
    graph = run.ColoredMoments(inst.n, mask)
    if "fragment_profiles" in row:
        run.require(inst.n==run.N and inst.is_stationary,"fragment profiles used outside a parent graph")
        directory = path.parent.parent if path.parent.name=="exclusion" else run.ARCHIVES
        graph.fragment_profiles = run.load_profiles(directory,row["fragment_profiles"],inst,short_cut,row.get("fragment_geometry",False))
    support = run.symmetric_support(inst, mask, short_cut)
    outer = support
    if row.get("contracted") is True:
        run.require(inst.n==run.N and inst.is_stationary, "parent contraction used on a fragment")
        if "fragment_support" in row:
            run.require(fragment_bounds is not None,"unverified moment fragment inventory")
            graph.fragment_bounds = fragment_bounds
            support = run.parent_moment_support(inst,mask,short_cut,fragment_bounds)
        else:
            support = run.cap_fragment_support(inst,mask,support,short_cut)
        if support is None:
            run.require(excluding and row["dual"] is None and row["lower"] is None, "invalid empty parent support")
            return {"nodes":1,"geometry_leaves":1,"orbit_audit":colored_orbit_audit(run,inst,graph,outer)}
    bands = None
    if "energy_extents" in row:
        run.require(inst.is_stationary and inst.n==run.N and graph.fragment_bounds is not None
                    and isinstance(row["energy_extents"],list) and row["energy_extents"],"invalid edge energy premises")
        for receipts in row["energy_extents"]:
            run.require(support is not None,"extra energy extent after empty support")
            support = run.energy_extent_box(inst,graph,support,graph.fragment_bounds,receipts)
        if support is None:
            run.require(excluding and row["dual"] is None and row["lower"] is None,"invalid empty energy extent")
            return {"nodes":len(row["energy_extents"]),"geometry_leaves":1,
                    "orbit_audit":colored_orbit_audit(run,inst,graph,outer)}
    if "stationary_extents" in row:
        run.require(inst.is_stationary and inst.n==run.N and graph.fragment_bounds is not None and
                    isinstance(row["stationary_extents"],list) and row["stationary_extents"],
                    "invalid stationary extent premises")
        for rows in row["stationary_extents"]:
            run.require(support is not None,"extra stationary extent after empty support")
            support = run.stationary_extent_box(graph,inst,support,short_cut,graph.fragment_bounds,rows,audit=audit)
        if support is None:
            run.require(excluding and row["dual"] is None and row["lower"] is None,"invalid empty stationary extent")
            return {"nodes":len(row["stationary_extents"]),"geometry_leaves":1,
                    "orbit_audit":colored_orbit_audit(run,inst,graph,outer)}
    if "marginal_chain" in row:
        run.require(inst.n==run.N and inst.is_stationary and "cap" not in row and
                    isinstance(row["marginal_chain"],list) and row["marginal_chain"],
                    "invalid stationary marginal refinement")
        for proof in row["marginal_chain"]:
            run.require(support is not None,"marginal proof follows empty support")
            support,bands = run.marginal_sublevel(graph,inst,support,proof,short_cut,bands=bands,
                                                   disjoint=row.get("disjoint_marginals") is True)
        if support is None:
            run.require(excluding and row["dual"] is None and row["lower"] is None,
                        "incorrect empty marginal refinement")
            return {"nodes":len(row["marginal_chain"]),"geometry_leaves":1,
                    "orbit_audit":colored_orbit_audit(run,inst,graph,outer)}
    if "cap" in row:
        run.require(inst.n<run.N and not excluding,"invalid conditional fragment")
        inst = run.replace(inst,U=F(row["cap"]))
        if "fragment_support" in row:
            run.require(fragment_bounds is not None and all(s<inst.n for s,c,*v in row["fragment_support"]),
                        "unverified or circular proper fragment premise")
            graph.fragment_bounds = fragment_bounds
        support = run.cap_fragment_root_box(inst,mask,support,short_cut,graph.fragment_bounds)
        model = None if support is None else run.cap_fragment_geometry(inst,mask,support,graph.fragment_bounds)
        orbits = {o[0]:o for o in graph.edge_orbits()}
        if audit is not None and model is not None and row["coordinates"]:
            audit(model)
        for e,sign,receipt in row["coordinates"]:
            run.require(support is not None and e in orbits and sign in (-1,1),
                        "invalid conditional coordinate")
            objective = {model.variables["s"][e]:sign}
            bound = run.sdp.replay_certificate(model,receipt,objective)
            support = run.cap_edge_bound(support,orbits[e],sign,None if receipt["farkas"] else bound)
        lower = inst.U
        if row.get("nested_root") is True:
            run.require("cover" not in row and "proper_tree" not in row and support is not None and graph.fragment_bounds is not None,"invalid nested fragment root")
            directory = path.parent if path.parent.name=="archives" else run.ARCHIVES
            support = run.nested_fragment_root_domain(graph,inst,short_cut,support,row,directory)
        if support is None:
            run.require(row["dual"] is None,"unexpected moment on empty sublevel")
        elif "proper_tree" in row:
            run.require(row["dual"] is None and "cover" not in row and (graph.fragment_bounds is not None or inst.n==5),
                        "unattached proper fragment tree")
            directory = path.parent if path.parent.name=="archives" else run.ARCHIVES
            cover = [] if "frontier_costs" in row else None
            _,lower,_ = run.proper_tree_walk(inst,mask,short_cut,support,graph.fragment_bounds,row,directory,cost_cover=cover)
            if cover is not None:
                run.require(sorted(cover)==row["frontier_costs"],"embedded fragment frontier differs from the replay")
        elif "cover" in row:
            cover = row["cover"]
            e = cover["edge"]
            run.require(row["dual"] is None and type(e) is int and e in orbits, "invalid moment cover axis")
            leaf_graph = run.ColoredMoments(inst.n,mask,fixed=(e,))
            leaf_graph.fragment_bounds = graph.fragment_bounds
            maximum = cover.get("maximum") is True
            if maximum:
                leaf_graph.order = tuple((e,f) for f in orbits[e] if f!=e)
            if "nested_maxima" in row:
                run.require(maximum and graph.fragment_bounds is not None and cover.get("root_normalization") is False,
                            "nested maximum cover lacks its parent premises")
                directory = path.parent if path.parent.name=="archives" else run.ARCHIVES
                leaf_graph.maximum_covers = run.maximum_cover_data(directory,row["nested_maxima"])
            if "root_fragment_budget" in row:
                run.require(maximum and leaf_graph.maximum_covers,"unattached fragment root budget")
                run.attach_fragment_root_budget(leaf_graph,inst,short_cut,row["root_fragment_budget"])
            cuts = list(map(F,cover["cuts"]))
            run.require(len(cuts)>=2 and (cuts[0],cuts[-1]) == support[e] and
                        all(a<b for a,b in zip(cuts,cuts[1:])) and len(cover["leaves"])==len(cuts)-1,
                        "incomplete moment cover")
            cover_graph = leaf_graph
            for a,b,leaf in zip(cuts[:-1],cuts[1:],cover["leaves"],strict=True):
                box = run.fragment_cover_box(inst,mask,support,short_cut,e,orbits[e],a,b,maximum)
                if "outer_only" in leaf:
                    run.require(leaf["outer_only"] is True and cover_graph.maximum_covers,"unattached outer fragment bin")
                    leaf = {k:v for k,v in leaf.items() if k!="outer_only"}
                    leaf_graph = run.ColoredMoments(inst.n,mask,fixed=(e,))
                    leaf_graph.order,leaf_graph.fragment_bounds = cover_graph.order,cover_graph.fragment_bounds
                elif cover_graph.maximum_covers:
                    leaf_graph = run.copy(cover_graph)
                    leaf_graph.local_fragment_floors = {}
                    if box is not None and leaf_graph.geometry_budget is not None:
                        box = run.contract_geometric_budgets(box,leaf_graph.geometry_budget,leaf_graph.order)
                    if box is not None and row.get("nested_contraction") is True:
                        box = run.maximum_fragment_support(inst,mask,box,leaf_graph.maximum_covers,leaf_graph.fragment_bounds)
                    if box is not None:
                        box = run.local_fragment_support(leaf_graph,inst,box,short_cut,{},leaf_graph.maximum_covers)
                if box is None:
                    run.require(leaf=={"dual":None,"floor":None},"receipt on empty moment cell")
                else:
                    floor = leaf_graph.colored_floor(inst,box,leaf["dual"],
                                                    normalization=support if cover.get("root_normalization") is True else None,cap_premise=True)
                    run.require(leaf["floor"]==str(floor),"incorrect moment cell floor")
                    lower = min(lower,floor)
        else:
            lower = min(inst.U,graph.colored_floor(inst,support,row["dual"],cap_premise=True))
    else:
        lower = graph.colored_floor(inst, support, row["dual"],bands=bands)
    run.require(str(lower) == row["lower"] and (not excluding or lower > inst.U),
                "moment floor or exclusion differs")
    stats = {"size":inst.n,"mask":mask,"lower":str(lower),"nodes":len(row.get("proper_tree",{0:None})),
             "orbit_audit":colored_orbit_audit(run,inst,graph,support or outer)}
    if "proper_tree" in row:
        stats["inherited_leaves"] = sum("inherited_lower" in leaf for leaf in row["proper_tree"].values())
    elif "cover" in row:
        stats["cover_bins"] = len(row["cover"]["leaves"])
    return stats


def candidate_inventory(run):
    inventory = json.loads((run.CHECKPOINTS/"candidate_prefix_inventory.json").read_text())
    run.require(inventory["status"]=="verified_prefix" and inventory["journal_nodes"]==len(inventory["files"])-1,
                "candidate prefix has not finished its exact replay")
    for name,digest in inventory["premises"].items():
        paths = {p.name:p for p in (run.SETUP,run.RIGIDITY,run.RIGIDITY_EXTENSION)}
        run.require(name in paths and sha256(paths[name].read_bytes()).hexdigest()==digest,
                    "candidate replay premises differ from the verified prefix")
    run.require({p.name for p in (run.SETUP,run.RIGIDITY,run.RIGIDITY_EXTENSION) if p.exists()}
                ==set(inventory["premises"]), "candidate replay premise inventory differs")
    return inventory


def replay(seal, partial_allowed, moment=None, delta=False, candidate_tail=False, incremental=False, tree_prefix=None, overlay=None,
           moment_record=None,reuse_fragments=False,reuse_manifest=None):
    delta = delta or incremental
    if delta:
        partial_allowed = True
    started = monotonic()
    if not (sys.flags.no_site and sys.dont_write_bytecode):
        raise RuntimeError("replay child must start with -B -S")
    exp_calls = 0

    def forbid_exp(*args, **kwargs):
        nonlocal exp_calls
        exp_calls += 1
        raise RuntimeError("exact Morse replay requires Interval.exp")

    def replay_environment():
        return {"clarabel_imported": "clarabel" in sys.modules,
                "dsdp_imported": "dsdp" in sys.modules or "cvxopt.dsdp" in sys.modules,
                "math_exp_calls": exp_calls}

    sys.meta_path.insert(0, NoClarabel())
    math.exp = forbid_exp
    soft, hard = getrlimit(RLIMIT_AS)
    limit = 11 << 29
    setrlimit(RLIMIT_AS, (limit if soft < 0 else min(limit, soft), hard))

    import run_morse8_rho6 as run
    from verify_morse_base import replay_force_exclusion
    from Conjectures.MorseAnd2DLJ.m8_engine.core import master_verify as master
    from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import assert_no_clarabel

    assert_no_clarabel()
    setup = run.read_json(run.SETUP)
    instance, masks, census_details = replay_setup(run, setup)
    candidate = setup["candidate"]
    required = set(masks) - {candidate}
    if candidate_tail:
        inventory = candidate_inventory(run)
        with TemporaryDirectory(dir=RESULTS) as directory:
            journal = Path(directory)
            for src in (run.CHECKPOINTS/"localization").glob("*.json.gz"):
                run.require(src.is_file() and not src.is_symlink(),"invalid candidate journal file")
                os.link(src,journal/src.name)
            result = replay_localization_prefix(run,instance,setup,run.read_json(run.RIGIDITY),journal,inventory["files"])
            refreshed = dict(inventory,journal_nodes=result["nodes"],
                             files={p.name:sha256(p.read_bytes()).hexdigest() for p in journal.glob("*.json.gz")})
        assert_no_clarabel()
        result.update(status="verified_candidate_prefix",prior_nodes=inventory["journal_nodes"],
                      additional_nodes=result["nodes"]-inventory["journal_nodes"],total_failures=0,
                      **replay_environment(),wall_seconds=monotonic()-started,
                      peak_rss_kib=getrusage(RUSAGE_SELF).ru_maxrss)
        refreshed["latest_tail"] = result
        write_report(run.CHECKPOINTS/"candidate_prefix_inventory.json",refreshed)
        write_report(RESULTS/"symmetric_candidate_tail_report.json",result)
        print(json.dumps(result,sort_keys=True),flush=True)
        return
    exclusions = {}
    callbacks = {}

    def add(path, fn):
        callbacks[path.relative_to(run.ARCHIVES).as_posix()] = fn

    for extent in run.ARCHIVES.glob("candidate_extent_*.json.gz"):
        count = int(extent.name.removeprefix("candidate_extent_").removesuffix(".json.gz"))
        run.require(count>0 and extent.name==f"candidate_extent_{count}.json.gz","invalid candidate extent name")
        add(extent,lambda path,audit,count=count:{"round":count,"edges":len(run.verified_extent(path.parent,count,False,audit))})

    add(run.SETUP, lambda path, audit: census_details)
    bounds = {}
    deletions = {}

    def tables(path, audit):
        checked, details = replay_subclusters(run, instance, masks, path, audit)
        bounds.update(checked)
        return details

    def deletion_table(path, audit):
        run.require(bool(bounds), "subcluster deletion lacks replayed nonstationary tables")
        records = run.fragment_deletions(masks, candidate, bounds)
        run.require(run.read_json(path) == records, "subcluster deletion differs from exact replay")
        deletions.update(records)
        return {"excluded": len(records)}

    # Deletion certificates are replayed against the exact fragment bounds.
    if run.TABLES.exists() and run.DELETIONS.exists():
        table_summary = None

        def tables_and_deletions(path, audit):
            nonlocal table_summary
            if table_summary is None:
                table_summary = tables(path, audit)
                deletion_table(path.with_name(run.DELETIONS.name), audit)
            return table_summary
        add(run.TABLES, tables_and_deletions)
        add(run.DELETIONS, lambda path, audit: {"records": len(run.read_json(path))})
        claimed_deletions = {int(mask) for mask in run.read_json(run.DELETIONS)}
        run.require(claimed_deletions <= required, "deletion table claims an unrelated graph")
    else:
        run.require(not run.DELETIONS.exists(), "deletion table lacks fragment certificates")
        claimed_deletions = set()
        if run.TABLES.exists():
            add(run.TABLES, tables)

    cap_deletions = {}
    claimed_caps = set()
    if run.CAPS.exists():
        run.require(run.DELETIONS.exists(), "capped fragment archive lacks base deletion coverage")
        base_deletions = run.read_json(run.DELETIONS)
        claimed_caps = {int(mask) for mask in run.read_json(run.CAPS)["exclusions"]}
        run.require(claimed_caps <= required - claimed_deletions, "cap table claims an unrelated graph")

        def caps(path, audit):
            checked, stats = replay_caps(run, instance, masks, candidate, base_deletions, path, audit)
            cap_deletions.update(checked)
            return stats

        add(run.CAPS, caps)

    support_cut = None

    def support_separation(path, audit):
        from Conjectures.MorseAnd2DLJ.m8_engine.core.separation import replay_separation

        nonlocal support_cut
        if support_cut is None:
            payload = run.read_json(path)
            tau = F(payload["tau"])
            separation = run.base.read_separation(payload["separation"])
            run.require(tau == F(1, 5) and separation.r_min > instance.r_min,
                        "unexpected separation refinement")
            replay_separation(run.D, run.N, run.POTENTIAL, run.UPPER, run.LOWER, tau, separation)
            support_cut = separation.r_min
        return {"r_min": str(support_cut)}

    has_support_cut = run.SUPPORT_SEPARATION.is_file()
    if has_support_cut:
        add(run.SUPPORT_SEPARATION, support_separation)

    from functools import lru_cache

    cached_fragment_root = None
    cached_fragment_floors = {}
    fragment_digests = {}
    matched_fragments = set()
    if reuse_fragments:
        run.require((tree_prefix is not None or moment is not None) and not (seal or partial_allowed or candidate_tail),
                    "prior fragment replay applies only to isolated moment and tree-prefix checks")
        previous = json.loads((run.CHECKPOINTS/"verified_packed_progress.json").read_text())
        run.require(previous["scope"]=="verified_packed_snapshot" and previous["algorithm"]=="sha256",
                    "missing independently replayed packed inventory")
        cached_fragment_root = run.ARCHIVES
        cached_fragment_floors = previous["verified_fragment_floors"]
        fragment_digests = previous["archives"]

    @lru_cache(maxsize=None)
    def fragment_moment(path, size, code, audit=None):
        support_separation(path.parent / run.SUPPORT_SEPARATION.name, None)
        child = run.replace(instance, n=size, is_stationary=False)
        if reuse_fragments and path.parent==cached_fragment_root and path.name in cached_fragment_floors:
            payload = path.read_bytes()
            run.require(sha256(payload).hexdigest()==fragment_digests[path.name],"replayed fragment archive has changed")
            row = json.loads(run.gzip.decompress(payload))
            matched_fragments.add(path.name)
        else:
            row = run.read_json(path)
        if path.parent==cached_fragment_root and path.name in cached_fragment_floors:
            lower = cached_fragment_floors[path.name]
            run.require(row["size"]==size and row["mask"]==code and F(lower)==F(row["lower"]),
                        "cached fragment bound differs from its matched archive")
            return {"lower":lower,"reused_from_verified_inventory":True}
        run.require(all(s<size for s,c,*rev in row.get("fragment_support",[])),
                    "fragment premises do not decrease in size")
        deps = moment_dependencies(row,path.parent,audit)
        return replay_moment(run, child, code, path, support_cut, False,deps,audit)

    for path in run.ARCHIVES.glob("moment_fragment_*.json.gz"):
        fields = path.name.removesuffix(".json.gz").split("_")[2:]
        run.require(len(fields) in (2,3), "invalid fragment filename")
        size, code, *rev = map(int,fields)
        run.require(size in run.SIZES and 0 <= code < 1 << math.comb(size,2) and
                    path == run.fragment_moment_path(path.parent,size,code,*rev), "unknown moment fragment")
        add(path, lambda path, audit, size=size, code=code: fragment_moment(path, size, code, audit))

    def moment_dependencies(record,root,audit):
        if "size" in record:
            for size,code,*rev in record.get("proper_fragment_trees",()):
                run.require(size in run.SIZES and size<record["size"],"embedded fragment tree must decrease in size")
                fragment_moment(run.fragment_moment_path(root,size,code,*rev),size,code,audit)
        for size,code,*rev in record.get("nested_maxima",()):
            run.require(size in run.SIZES and type(record.get("size")) is int and size<record["size"],
                        "nested maxima must decrease the number of vertices")
            fragment_moment(run.fragment_moment_path(root,size,code,*rev),size,code,audit)
        if "fragment_support" not in record:
            return None
        tables_and_deletions(root/run.TABLES.name,audit)
        enhanced = dict(bounds)
        for size,code,*rev in record["fragment_support"]:
            run.require(size in run.SIZES and type(code) is int and (size,code) in bounds,
                        "unknown fragment support in symmetric moment")
            source = run.fragment_moment_path(root,size,code,*rev)
            lower = fragment_moment(source,size,code,audit)["lower"]
            enhanced[size,code] = max(enhanced[size,code],F(lower))
        return enhanced

    if moment:
        size, mask = moment
        run.require(size in (5, 6, 7, 8) and has_support_cut, "missing moment premises")
        support_separation(run.SUPPORT_SEPARATION, None)
        inst = run.replace(instance, n=size, is_stationary=size==8)
        path = run.exclusion_path(mask, "symmetric")
        excluding = size == 8 and path.exists()
        if moment_record is not None:
            run.require(Path(moment_record).name==moment_record and moment_record.endswith(".json.gz") and
                        (moment_record==f"moment_{size}_{mask}.json.gz" or moment_record.startswith(f"moment_{size}_{mask}_")),
                        "invalid named moment record")
            excluding = False
        if not excluding:
            paths = [p for p in run.CHECKPOINTS.glob(f"moment_{size}_{mask}*.json.gz")
                     if (p.name==f"moment_{size}_{mask}.json.gz" or p.name.startswith(f"moment_{size}_{mask}_"))]
            run.require(paths,"missing moment checkpoint")
            if moment_record is not None:
                path = run.CHECKPOINTS/moment_record
                run.require(path in paths,"named moment record is absent")
            else:
                path = max(paths,key=lambda p:F(run.read_json(p)["lower"]))
        verified_bounds = moment_dependencies(run.read_json(path),run.ARCHIVES,None)
        result = replay_moment(run, inst, mask, path, support_cut, excluding,verified_bounds)
        if reuse_fragments:
            result["hash_matched_fragment_dependencies"] = len(matched_fragments)
        assert_no_clarabel()
        print(json.dumps(dict(result, **replay_environment(),
                              wall_seconds=monotonic()-started, peak_rss_kib=getrusage(RUSAGE_SELF).ru_maxrss)))
        return

    journal_data = None
    if tree_prefix is not None:
        run.require(not seal and not partial_allowed and not delta and not incremental and Path(tree_prefix).name==tree_prefix
                    and tree_prefix.startswith(("colored_","radial_colored_","intersection_colored_","intersection_radial_colored_")) and tree_prefix.endswith(".json.gz"),
                    "invalid partial colored-tree request")
        journal_data,_ = run.read_colored_journal(run.CHECKPOINTS/tree_prefix)
        inventory = [run.exclusion_path(journal_data["mask"],"symmetric_tree")]
    else:
        inventory = (run.ARCHIVES / "exclusion").glob("*.json.gz")
    for path in inventory:
        label, stage = path.name.removesuffix(".json.gz").split(".")
        mask = int(label)
        run.require(label == str(mask) and mask in required - claimed_deletions
                    and mask not in exclusions and stage in run.STAGES,
                    "invalid or duplicate exclusion archive")
        exclusions[mask] = stage
        callback = master.exclusion_archive_replay(instance, mask)

        def exclusion(path, audit, callback=callback, stage=stage, *, prefix=None, frontier=None, separated=False):
            if stage=="marked_budget":
                mask = int(path.name.split(".")[0])
                root = path.parent.parent
                row = run.read_json(path)
                run.require(row["mask"]==mask and isinstance(row["face"],list),"invalid marked budget graph")
                support_separation(root/run.SUPPORT_SEPARATION.name,audit)
                deps = moment_dependencies(row,root,audit)
                premise = row["root_budget"]
                root_deps = moment_dependencies(premise,root,audit)
                slack,table = run.root_marginal_budget(instance,mask,support_cut,premise,root,root_deps,audit=audit)
                hulls = run.cost_energy_hulls(mask,table)
                records = {}
                for item in row["fragments"]:
                    key = item["weak"],item["sign"],item["mode"]
                    run.require(key not in records,"repeated marked fragment")
                    records[key] = run.marked_fragment_floor(instance,support_cut,item)
                face = row["face"]
                guests = run.face_guests(mask,face) if face else []
                run.require((not face or len(guests)>=2) and
                            len(row["cases"])==(1<<max(0,len(guests)-1)),"incomplete marked orientation cover")
                for bits,(terms,mu,claimed) in enumerate(row["cases"]):
                    constraints = run.marked_case_rows(mask,face,bits,deps,records)
                    value = run.marked_budget_dual(instance,constraints,hulls,terms,mu)
                    run.require(str(value)==claimed and value>slack,"marked budget remains feasible")
                return {"nodes":len(row["cases"]),"violations":0}
            if stage == "normal_faces":
                mask = int(path.name.split(".")[0])
                root = path.parent.parent
                tables_and_deletions(root / run.TABLES.name, audit)
                support_separation(root / run.SUPPORT_SEPARATION.name, audit)
                run.require(run.read_json(path)=={"mask":mask} and
                            run.normal_face_support(instance,mask,run.sdp.initial_box(instance,mask),
                                                    bounds,support_cut) is None,
                            "stationary face bounds leave a nonempty support")
                return {"nodes":1,"geometry_leaves":1}
            if stage in ("fragment_dual", "force_moment"):
                mask = int(path.name.split(".")[0])
                archive_root = path.parent.parent
                tables_and_deletions(archive_root / run.TABLES.name, audit)
                record = run.read_json(path)
                if stage == "fragment_dual":
                    enhanced = dict(bounds)
                    for size, code, *rev in record["fragments"]:
                        run.require(size in run.SIZES and type(code) is int and (size,code) in bounds,
                                    "unknown fragment packing support")
                        source = run.fragment_moment_path(archive_root,size,code,*rev)
                        floor = fragment_moment(source, size, code, audit)["lower"]
                        enhanced[size,code] = max(enhanced[size,code], F(floor))
                    lower = run.combined_fragment_floor(mask, enhanced, record["weights"])
                    run.require(lower > instance.U and str(lower)==record["lower"],
                                "fragment combination remains open")
                    return {"nodes":1, "lower":str(lower)}
                support_separation(archive_root / run.SUPPORT_SEPARATION.name, audit)
                enhanced = moment_dependencies(record,archive_root,audit)
                budget = None
                if "root_budget" in record:
                    source = record["root_budget"]
                    root_bounds = moment_dependencies(source,archive_root,audit)
                    budget = run.root_marginal_budget(instance,mask,support_cut,source,archive_root,root_bounds,audit=audit)
                def force_leaf(box,leaf,orientation=None):
                    model = run.force_moment_model(instance,mask,box,support_cut,
                                                   bounds if enhanced is None else enhanced,leaf["cuts"],budget,orientation)
                    lower = None
                    if model is not None:
                        audit(model)
                        proved = run.sdp.replay_certificate(model,leaf["dual"])
                        if not leaf["dual"]["farkas"]:
                            lower = run.base.round_down(proved)
                    else:
                        run.require(leaf["dual"] is None,"empty support carries a dual")
                    run.require(leaf["lower"]==(None if lower is None else str(lower)) and
                                (lower is None or lower>instance.U),"force moment graph remains open")
                root_box = run.sdp.initial_box(instance,mask)
                if "nodes" not in record:
                    force_leaf(root_box,record)
                    return {"nodes":1,"lower":record["lower"]}
                run.require(record["mask"]==mask and enhanced is not None,"invalid ordered force tree")
                pending = run.force_tree_roots(root_box,record.get("orientation_face"),record.get("sharp_heights") is True)
                seen = set()
                leaves = 0
                while pending:
                    i,box,orientation = pending.pop()
                    key = str(i)
                    run.require(key not in seen and key in record["nodes"],"incomplete ordered force tree")
                    seen.add(key)
                    leaf = record["nodes"][key]
                    if "split" in leaf:
                        run.require(set(leaf)=={"split"},"ambiguous ordered force split")
                        e,cut = leaf["split"]
                        left,right = run.loc._child_boxes(box,e,F(cut))
                        pending.extend(((2*i+1,left,orientation),(2*i+2,right,orientation)))
                    else:
                        force_leaf(box,leaf,orientation)
                        leaves += 1
                run.require(seen==set(record["nodes"]),"unreachable ordered force nodes")
                return {"nodes":len(seen),"leaves":leaves}
            if stage == "symmetric_tree":
                mask = int(path.name.split(".")[0])
                tree = prefix if prefix is not None else run.read_json(path)
                if "intersected_prefixes" in tree:
                    run.require(prefix is None and set(tree)<={"mask","intersected_prefixes","transferred_budgets","transferred_geometry"} and tree["mask"]==mask
                                and len(tree["intersected_prefixes"])==2,"invalid colored-tree intersection")
                    covers = []
                    counts = []
                    for source in tree["intersected_prefixes"]:
                        cover = []
                        counts.append(exclusion(path,audit,stage="symmetric_tree",prefix=source,frontier=cover))
                        covers.append(cover)
                    intersections = run.intersect_frontiers(mask,*covers,transferred=tree.get("transferred_budgets") is True,
                                                            spatial=tree.get("transferred_geometry") is True)
                    run.require(next(intersections,None) is None,"partial colored-tree covers still overlap")
                    return {"nodes":sum(c["nodes"] for c in counts),"leaves":sum(c["closed_leaves"] for c in counts),
                            "violations":0}
                run.require(tree["mask"]==mask and "fragment_support" in tree,"unrelated compact tree")
                if "intersection_cover" in tree:
                    joint = tree["intersection_cover"]
                    run.require(set(joint)<={"prefixes","cells","transferred_budgets","energy_profiles","transferred_geometry","separated_geometry"} and len(joint["prefixes"])==2,"invalid combined frontier")
                    run.require("separated_geometry" not in joint or joint["separated_geometry"] is True
                                and joint.get("energy_profiles") is True,"unattached spatial energy profiles")
                    covers = []
                    for source in joint["prefixes"]:
                        run.require("intersection_cover" not in source and "intersected_prefixes" not in source,
                                    "combined frontier needs two ordinary covers")
                        open_cover = []
                        exclusion(path,audit,stage="symmetric_tree",prefix=source,frontier=open_cover,
                                  separated=joint.get("separated_geometry") is True)
                        covers.append(open_cover)
                    if joint.get("energy_profiles") is True:
                        run.require(joint.get("transferred_budgets") is True,"frontier energy lacks transferred sublevels")
                        _,cells = run.intersection_energy_cells(mask,*covers,spatial=joint.get("transferred_geometry") is True)
                    else:
                        _,cells = run.canonical_intersection_cells(mask,*covers,transferred=joint.get("transferred_budgets") is True)
                    run.require(cells and cells==joint["cells"],"intersection cells differ from the two replayed covers")
                support_separation(path.parent.parent/run.SUPPORT_SEPARATION.name,audit)
                deps = moment_dependencies(tree,path.parent.parent,audit)
                profiles = run.load_profiles(path.parent.parent,tree.get("fragment_profiles",[]),instance,support_cut,
                                             tree.get("fragment_geometry",False))
                fragment_costs = (run.load_fragment_costs(path.parent.parent,tree["fragment_profiles"],instance,support_cut)
                                  if tree.get("cell_fragment_costs") is True else {})
                cover_refs = tree.get("maximum_fragment_covers",())
                for size,code,*rev in cover_refs:
                    run.require(size in run.SIZES,"invalid maximum fragment size")
                    source = run.fragment_moment_path(path.parent.parent,size,code,*rev)
                    fragment_moment(source,size,code,audit)
                max_covers = run.maximum_cover_data(path.parent.parent,cover_refs)
                bin_sources = (run.fragment_bin_sources(path.parent.parent,cover_refs,instance,support_cut)
                               if tree.get("fragment_bin_costs") is True else {})
                proper_refs = tree.get("proper_fragment_trees",())
                for size,code,*rev in proper_refs:
                    run.require(size in run.SIZES,"invalid embedded fragment size")
                    fragment_moment(run.fragment_moment_path(path.parent.parent,size,code,*rev),size,code,audit)
                proper_sources = run.proper_frontier_data(path.parent.parent,proper_refs)
                projection_sources = run.projection_frontier_data(path.parent.parent,tree,proper_sources)
                if "projection_fragment_ref" in tree:
                    size,code,revision = tree["projection_fragment_ref"]
                    fragment_moment(run.fragment_moment_path(path.parent.parent,size,code,revision),size,code,audit)
                contact_frontiers = run.fragment_frontier_counts(proper_sources)
                prior = None
                geometry = {} if tree.get("geometric_budget") is True else None
                if "root_budget" in tree:
                    source = tree["root_budget"]
                    root_bounds = moment_dependencies(source,path.parent.parent,audit)
                    prior = run.root_marginal_budget(instance,mask,support_cut,source,path.parent.parent,root_bounds,
                                                     audit=audit,geometry=geometry)
                run.require(geometry is None or prior is not None,"unattached quadratic root slack")
                mark_root = run.tree_mark(mask,tree)
                marked_values = {}
                for r in tree.get("marked_fragments",[]):
                    key = r["weak"],r["sign"],r["mode"]
                    run.require(mark_root is not None and key not in marked_values,"unexpected marked fragment")
                    marked_values[key] = run.marked_fragment_floor(instance,support_cut,r)
                run.require(tree.get("geometry_scope") in (None,"branch") and
                            (not tree.get("geometry_scope") or geometry is not None),"invalid geometric budget scope")
                run.require(not tree.get("ancestor_budgets") or tree.get("geometry_scope")=="branch",
                            "ancestor geometry lacks a branch premise")
                global_prior = prior
                global_geometry = geometry
                pair_images = (run.paired_fragment_images(mask,run.symmetric_support(instance,mask,support_cut),prior,
                                                          tree["paired_fragment_projection"],projection_sources)
                               if "paired_fragment_projection" in tree else None)
                joint_costs = None
                if tree.get("paired_energy_premise") is True:
                    s,c,index = tree["paired_fragment_projection"]
                    joint_costs = run.embedded_cover_domains(mask,run.symmetric_support(instance,mask,support_cut),prior,
                                                            (s,c),index,projection_sources,cost_cases=True,allow_above_cap=True)
                checked_frames = set()
                pending = [(*entry,run.intersection_geometry(tree,entry[0],geometry)) for entry in
                           run.budget_tree_domains(mask,run.symmetric_support(instance,mask,support_cut),tree,prior,proper_sources)]
                root_ids = {entry[0] for entry in pending}
                missing_ids = set()
                visited = set()
                leaf_count = 0
                while pending:
                    i,raw,fixed,order,sign,prior,geometry = pending.pop()
                    mark = run.case_mark(mark_root,sign,tree)
                    key = str(i)
                    if prefix is not None and key not in tree["nodes"]:
                        missing_ids.add(i)
                        if frontier is not None:
                            clipped = run.tree_cell_support(instance,mask,raw,fixed,support_cut,deps,mark,sign,prior,tree)
                            if clipped is not None:
                                clipped = run.loc._clip_order(clipped,order)
                            if clipped is not None and geometry is not None:
                                clipped = run.contract_geometric_budgets(clipped,geometry,order)
                            if clipped is not None:
                                budgets = [prior] if prior is not None else []
                                energy_sources = []
                                if geometry is not None:
                                    for data in (geometry,*geometry.get("ancestors",())):
                                        source = data["slack"],data["table"]
                                        if source not in budgets:
                                            budgets.append(source)
                                        if "energy_floor" in data:
                                            energy_sources.append((data["energy_floor"],data["table"]))
                                    if separated:
                                        energy_sources.extend(run.separated_frontier_profiles(mask,clipped,geometry))
                                frontier.append((i,clipped,order,tuple(budgets),tuple(energy_sources),geometry))
                        continue
                    run.require(key in tree["nodes"] and key not in visited,"incomplete or repeated moment node")
                    visited.add(key)
                    row = tree["nodes"][key]
                    if prefix is not None:
                        row = tree.get("recovered_leaves",{}).get(key,row)
                    if "enclosing_frame" in row:
                        index = row["enclosing_frame"]
                        frames = tree.get("enclosing_frames",())
                        run.require(i in root_ids and "intersection_cover" in tree and set(row)=={"enclosing_frame"}
                                    and type(index) is int and 0<=index<len(frames),"unattached enclosing frame")
                        source = frames[index]
                        moment = "members" in source
                        expected = {"box","extent","members","dual","lower"} if moment else {"box","extent"}
                        if "refined_fragments" in source:
                            run.require(moment and source["refined_fragments"] is True and tree.get("cell_fragment_costs") is True,
                                        "unattached enclosing fragment bounds")
                            expected.add("refined_fragments")
                        if "projected_fragments" in source:
                            run.require(source.get("refined_fragments") is True and source["projected_fragments"] is True
                                        and pair_images is not None,"unattached common fragment projection")
                            expected.add("projected_fragments")
                        run.require(set(source)==expected
                                    and (not moment or i in source["members"]),"invalid enclosing frame payload")
                        hull = tuple((F(a),F(b)) for a,b in source["box"])
                        run.require(len(hull)==len(raw) and all(0<l<=a<=b<=h for (a,b),(l,h) in zip(raw,hull,strict=True)),
                                    "the enclosing frame misses this root")
                        if index not in checked_frames:
                            graph,domain = run.enclosing_frame_support(instance,mask,hull,support_cut,deps,global_prior)
                            if domain is None:
                                run.require(source["extent"] is None,"unexpected proof on empty enclosing geometry")
                            else:
                                run.require(source["extent"] is not None,"missing enclosing frame proof")
                                domain = run.stationary_extent_box(graph,instance,domain,support_cut,deps,source["extent"],audit=audit)
                            if moment:
                                run.require(domain is not None,"enclosing moment has an empty domain")
                                g = run.enclosing_moment_graph(mask,tree,source["members"],domain,global_geometry)
                                g.fragment_bounds,g.fragment_profiles = deps,profiles
                                g.maximum_covers,g.prior_budget = max_covers,global_prior
                                g.frontier_contacts = contact_frontiers
                                g.five_frontiers = proper_sources.get((5,0),())
                                g.six_frontiers = proper_sources.get((6,0),())
                                g.gradient_short_cut = support_cut
                                if source.get("refined_fragments"):
                                    domain = run.enclosing_fragment_domain(g,instance,domain,support_cut,fragment_costs,bin_sources,proper_sources)
                                if source.get("projected_fragments"):
                                    run.require(domain is not None,"paired projection has an empty common domain")
                                    changed,comparisons = run.paired_fragment_projection(g,domain,pair_images)
                                    run.require(changed!=domain or comparisons!=g.order,"common paired projection supplied no contraction")
                                    domain,g.order = changed,comparisons
                                if domain is None:
                                    run.require(source["dual"] is None and source["lower"] is None,"extraneous enclosing moment proof")
                                else:
                                    floor = g.colored_floor(instance,domain,source["dual"])
                                    run.require(floor>instance.U and str(floor)==source["lower"],"enclosing moment remains open")
                                    colored_orbit_audit(run,instance,g,domain)
                            else:
                                run.require(domain is None,"enclosing frame remains feasible")
                            checked_frames.add(index)
                        leaf_count += 1
                        continue
                    if "shell_rank" in row:
                        run.require(set(row)=={"shell_rank","lower"},"ambiguous scalar shell leaf")
                        bound = run.shell_rank_scalar_floor(instance,raw,row["shell_rank"])
                        run.require(bound>instance.U and str(bound)==row["lower"],"scalar shell leaf remains open")
                        leaf_count += 1
                        continue
                    if "raw_radial_dual" in row:
                        run.require(i in root_ids and any(k in tree for k in ("outer_shell_cut","intersection_cover","star_shell","strong_six_maximum","embedded_cover"))
                                    and set(row)=={"raw_radial_dual","lower"},
                                    "unrelated radial shell certificate")
                        graph = run.ColoredMoments(instance.n,mask,fixed=fixed)
                        graph.order,graph.prior_budget = order,prior
                        graph.geometry_budget = geometry
                        graph.fragment_bounds,graph.fragment_profiles = deps,profiles
                        graph.maximum_covers = max_covers
                        graph.frontier_contacts = contact_frontiers
                        graph.five_frontiers = proper_sources.get((5,0),())
                        graph.six_frontiers = proper_sources.get((6,0),())
                        graph.gradient_short_cut = support_cut
                        bound = graph.colored_floor(instance,raw,row["raw_radial_dual"])
                        run.require(bound>instance.U and str(bound)==row["lower"],"radial shell bound remains open")
                        leaf_count += 1
                        continue
                    box = run.tree_cell_support(instance,mask,raw,fixed,support_cut,deps,mark,sign,prior,tree)
                    if box is not None and order:
                        box = run.loc._clip_order(box,order)
                    if "geometric_contraction" in row:
                        mode = row["geometric_contraction"]
                        run.require((mode is True or mode=="joint_radial") and box is not None,
                                    "invalid geometric interval premise")
                        box = run.contract_geometric_budgets(box,geometry,order)
                        if mode=="joint_radial":
                            box = run.joint_radial_support(box,geometry,order)
                        row = {k:v for k,v in row.items() if k!="geometric_contraction"}
                    graph = run.ColoredMoments(instance.n,mask,fixed=fixed)
                    graph.fragment_bounds = deps
                    graph.fragment_profiles = profiles
                    graph.maximum_covers = max_covers
                    graph.frontier_contacts = contact_frontiers
                    graph.five_frontiers = proper_sources.get((5,0),())
                    graph.six_frontiers = proper_sources.get((6,0),())
                    graph.gradient_short_cut = support_cut
                    graph.prior_budget = prior
                    graph.geometry_budget = geometry
                    graph.order = order
                    run.set_tree_mark(graph,mark,sign,marked_values)
                    bands = None
                    if "maximum_contraction" in row:
                        variant = row["maximum_contraction"]
                        run.require((variant is True or variant in ("overlap","packed_overlap")) and box is not None,
                                    "invalid fragment maximum clipping")
                        box = run.maximum_fragment_support(instance,mask,box,max_covers,deps if type(variant) is str else None,
                                                           packing=variant=="packed_overlap")
                        row = {k:v for k,v in row.items() if k!="maximum_contraction"}
                    if "local_fragment_costs" in row:
                        mode = row["local_fragment_costs"]
                        run.require((mode is True or mode=="maximum" and max_covers or mode=="maximum_radial" and max_covers and bin_sources)
                                    and box is not None,"invalid cell fragment premise")
                        box = run.local_fragment_support(graph,instance,box,support_cut,fragment_costs,
                                                         max_covers if mode in ("maximum","maximum_radial") else None,
                                                         bin_sources if mode=="maximum_radial" else None)
                        run.require(graph.local_fragment_floors,"cell fragment premise has no conditional bound")
                        row = {k:v for k,v in row.items() if k!="local_fragment_costs"}
                    if "proper_fragment_costs" in row:
                        run.require(row["proper_fragment_costs"] is True and proper_sources and box is not None,
                                    "unattached embedded fragment frontier")
                        box,improved = run.proper_frontier_support(graph,instance,box,support_cut,proper_sources)
                        run.require(improved,"embedded fragment frontier supplied no improved lower bound")
                        row = {k:v for k,v in row.items() if k!="proper_fragment_costs"}
                    if "proper_fragment_domains" in row:
                        variant = row["proper_fragment_domains"]
                        run.require((variant is True or variant=="ordered") and proper_sources and box is not None,
                                    "unattached embedded distance cover")
                        narrowed = run.proper_frontier_domains(graph,instance,box,support_cut,proper_sources,ordered=variant=="ordered")
                        run.require(narrowed!=box,"embedded cover supplied no distance contraction")
                        box = narrowed
                        row = {k:v for k,v in row.items() if k!="proper_fragment_domains"}
                    if "signed_force_cones" in row:
                        run.require(row["signed_force_cones"] is True and box is not None,"unattached signed force hull")
                        narrowed = run.signed_force_support(graph,instance,box,support_cut)
                        run.require(narrowed!=box,"signed force hull supplied no contraction")
                        box = narrowed
                        row = {k:v for k,v in row.items() if k!="signed_force_cones"}
                    if box is not None and "energy_partition" in tree:
                        size,code,cap = tree["energy_partition"]
                        box = run.proper_energy_support(graph,instance,box,support_cut,(size,code),F(cap),sign["fragment_energy"],proper_sources)
                    if box is not None and "strong_six_energy" in tree:
                        core = (tuple(tree["strong_six_maximum"]),)
                        sides = (core,()) if sign["six_high"] else ((),core)
                        box = run.proper_energy_support(graph,instance,box,support_cut,(6,0),F(tree["strong_six_energy"]),sides,proper_sources,ordered=True)
                    if "five_distances" in row:
                        run.require(box is not None and row["five_distances"],"unattached five-point clipping")
                        box,_ = run.five_distance_extents(graph,instance,box,support_cut,row["five_distances"])
                        row = {k:v for k,v in row.items() if k!="five_distances"}
                    if "paired_fragment_projection" in row:
                        run.require(box is not None and row["paired_fragment_projection"] is True and pair_images is not None,
                                    "unattached paired fragment projection")
                        narrowed,comparisons = run.paired_fragment_projection(graph,box,pair_images)
                        run.require(narrowed!=box or comparisons!=order,"paired fragment supplied no contraction")
                        box,graph.order,order = narrowed,comparisons,comparisons
                        row = {k:v for k,v in row.items() if k!="paired_fragment_projection"}
                    if "paired_fragment_energy_costs" in row:
                        mode = row["paired_fragment_energy_costs"]
                        run.require(box is not None and (mode is True or mode=="cell_budgets") and joint_costs is not None,
                                    "unattached paired fragment energy bounds")
                        box,improved = run.apply_paired_energy(graph,instance,box,support_cut,tuple(tree["paired_fragment_projection"][:2]),
                                                               joint_costs,cell_budgets=mode=="cell_budgets")
                        run.require(improved,"paired fragment energies supply no stronger bound")
                        row = {k:v for k,v in row.items() if k!="paired_fragment_energy_costs"}
                    if "cell_coordinates" in row:
                        run.require(box is not None,"coordinate dual on an empty colored cell")
                        box = run.stationary_extent_box(graph,instance,box,support_cut,deps,row["cell_coordinates"],audit=audit)
                        row = {k:v for k,v in row.items() if k!="cell_coordinates"}
                    if tree.get("budget_bands") is True:
                        box,bands = run.budget_domains(box,prior)
                    if "cell_marginal" in row:
                        run.require(box is not None,"marginal on empty geometric support")
                        radon = row.get("marginal_radon") is True
                        box,bands = run.local_marginal_domain(graph,instance,box,row["cell_marginal"],bands,radon=radon)
                        row = {k:v for k,v in row.items() if k!="cell_marginal"}
                        if radon:
                            run.require(box is None,"marginal Radon cover leaves admissible cells")
                            row = {k:v for k,v in row.items() if k!="marginal_radon"}
                    if box is None:
                        run.require(row=={"empty":True},"wrong geometric moment closure")
                    elif "split" in row:
                        run.require(set(row)<={"split","child_budget","secondary_budget"},"ambiguous moment split")
                        prior,geometry = run.inherit_cell_budget(graph,instance,box,row,bands,tree,prior,geometry)
                        e,cut = row["split"]
                        children = run.colored_children(mask,box,fixed,order,e,F(cut),tree.get("orbit_maximum") is True,mark)
                        pending.extend(((2*i+1,*children[0],sign,prior,geometry),(2*i+2,*children[1],sign,prior,geometry)))
                        continue
                    else:
                        floor = graph.colored_floor(instance,box,row["dual"],bands=bands)
                        run.require(floor>instance.U and row["lower"]==str(floor),"moment leaf remains open")
                        colored_orbit_audit(run,instance,graph,box)
                    leaf_count += 1
                if prefix is not None:
                    incomplete = set()
                    for i in missing_ids:
                        while i not in root_ids:
                            i = (i-1)//2
                        incomplete.add(i)
                    return {"nodes":len(visited),"closed_leaves":leaf_count,"root_cases":len(root_ids),
                            "closed_root_cases":len(root_ids)-len(incomplete),"open_cells":len(missing_ids),"violations":0}
                run.require(visited==set(tree["nodes"]), "unreachable moment node")
                return {"nodes":len(visited),"leaves":leaf_count,"violations":0}
            if stage == "partition_moment":
                mask = int(path.name.split(".")[0])
                record = run.read_json(path)
                vertices = record["vertices"]
                run.require(record["mask"]==mask and len(vertices) in (2,3) and
                            all(type(v) is int and 0<=v<run.N for v in vertices) and
                            sorted(set(vertices))==vertices,"invalid partition vertices")
                support_separation(path.parent.parent/run.SUPPORT_SEPARATION.name,audit)
                raw = run.symmetric_support(instance,mask,support_cut)
                physical = run.cap_fragment_support(instance,mask,raw,support_cut)
                run.require(physical is not None,"unexpected empty partition support")
                graph,box = run.partition_domain(run.partition_signature(mask,vertices,physical))
                floor = graph.colored_floor(instance,box,record["dual"])
                run.require(record["lower"]==str(floor) and floor>instance.U,"partition remains open")
                return {"nodes":1,"lower":str(floor),"orbit_audit":colored_orbit_audit(run,instance,graph,box)}
            if stage == "star_moment":
                mask = int(path.name.split(".")[0])
                signature = run.star_signature(mask)
                record = run.read_json(path)
                run.require(tuple(record["signature"]) == signature, "incorrect weak-edge histogram")
                support_separation(path.parent.parent / run.SUPPORT_SEPARATION.name, audit)
                graph, support = run.star_domain(instance, signature, support_cut)
                lower = graph.colored_floor(instance, support, record["dual"])
                run.require(str(lower) == record["lower"] and lower > instance.U,
                            "star histogram remains open")
                return {"nodes":1, "lower":str(lower),
                        "orbit_audit":colored_orbit_audit(run,instance,graph,support)}
            if stage == "symmetric":
                support_separation(path.parent.parent / run.SUPPORT_SEPARATION.name, audit)
                deps = moment_dependencies(run.read_json(path),path.parent.parent,audit)
                return replay_moment(run, instance, int(path.name.split(".")[0]), path, support_cut, True,deps,audit)
            if stage == "force_branch":
                graph_mask = int(path.name.split(".", 1)[0])
                archive_root = path.parent.parent
                if run.TABLES.exists() and run.DELETIONS.exists():
                    tables_and_deletions(archive_root / run.TABLES.name, audit)
                if has_support_cut:
                    support_separation(archive_root / run.SUPPORT_SEPARATION.name, audit)
                model = partial(run.curved_exclusion_model, fragment_bounds=bounds or None)
                support = partial(run.fragment_exclusion_support, fragment_bounds=bounds or None)
                with (patch.object(run.base, "force_model", model),
                      patch.object(run.base, "exclusion_support", support)):
                    return replay_force_exclusion(path, instance, graph_mask, audit, run.LOWER,
                                                  short_cut=support_cut)
            stats = callback(path, audit)
            if stage in ("root_lp", "root_sdp"):
                run.require(stats["nodes"] == 1, "root archive contains a split")
            if stage == "root_lp":
                run.require(stats["psd_leaves"] == 0, "LP archive contains a PSD dual")
            return stats
        if journal_data is not None:
            cover = [] if overlay is not None else None
            result = exclusion(path,None,prefix=journal_data,frontier=cover,separated=overlay is not None)
            if overlay is not None:
                run.require(Path(overlay).name==overlay and overlay.startswith(("colored_","radial_colored_"))
                            and overlay.endswith(".json.gz") and overlay!=tree_prefix,"invalid companion colored tree")
                other,_ = run.read_colored_journal(run.CHECKPOINTS/overlay)
                second = []
                result["companion"] = exclusion(path,None,prefix=other,frontier=second,separated=True)
                raw_count = sum(1 for _ in run.intersect_frontiers(mask,cover,second))
                overlaps,cells = run.intersection_energy_cells(mask,cover,second,spatial=True)
                result.update(frontier_sizes=[len(cover),len(second)],overlap_cases=raw_count,
                              overlaps_after_budgets=overlaps,canonical_cells=len(cells))
                if not overlaps:
                    run.publish_exclusion_json(mask,"symmetric_tree",{"mask":mask,"intersected_prefixes":[journal_data,other],
                                                                      "transferred_budgets":True,"transferred_geometry":True})
                else:
                    run.write_json(run.CHECKPOINTS/f"frontier_intersection_{mask}.json.gz",{"prefixes":[journal_data,other],
                                                                                        "transferred_budgets":True,"energy_profiles":True,"transferred_geometry":True,"separated_geometry":True,"cells":cells})
            assert_no_clarabel()
            if reuse_fragments:
                result["hash_matched_fragment_dependencies"] = len(matched_fragments)
            print(json.dumps(dict(result,mask=mask,checkpoint=tree_prefix,mode="partial_tree_replay",
                                  **replay_environment(),wall_seconds=monotonic()-started,
                                  peak_rss_kib=getrusage(RUSAGE_SELF).ru_maxrss)),flush=True)
            return
        add(path, exclusion)

    rigidity = None
    if run.RIGIDITY.exists():
        rigidity = run.read_json(run.RIGIDITY)
        run.require((rigidity["bits"], rigidity["slices"], F(rigidity["R_max"])) == (160, 32, run.RADIUS),
                    "unexpected rigidity parameters")
        certificate = run.loc.verify_rigidity_ball(rigidity, run.POTENTIAL)
        krawczyk = rigidity["krawczyk"]
        run.require(F(krawczyk["threshold"]) == instance.U and certificate.radius == run.RADIUS,
                    "rigidity proof uses an unrelated threshold")
        add(run.RIGIDITY, lambda path, audit: {"R_max": rigidity["R_max"]})
    if run.CANDIDATE.exists():
        run.require(rigidity is not None, "localization lacks separate rigidity certificate")
        add(run.CANDIDATE, partial(replay_localization, run, instance, setup, rigidity))

    missing = sorted(required - claimed_deletions - claimed_caps - exclusions.keys())
    complete = not missing and run.CANDIDATE.exists() and run.DELETIONS.exists()
    run.require(complete or partial_allowed,
                f"incomplete proof: {len(missing)} non-candidate graphs open, "
                f"candidate archive present={run.CANDIDATE.exists()}")
    prefix_location = None
    reused = {}
    reused_auxiliary = set()
    reused_location = None
    packed_checkpoint = run.CHECKPOINTS/"verified_packed_progress.json"
    earlier_prefix = candidate_inventory(run) if incremental else None
    if partial_allowed:
        with TemporaryDirectory(dir=RESULTS) as directory:
            snapshot = Path(directory) / "archives"
            for name in callbacks:
                source, destination = run.ARCHIVES / name, snapshot / name
                run.require(source.is_file() and not source.is_symlink(), "invalid proof archive")
                destination.parent.mkdir(parents=True, exist_ok=True)
                os.link(source, destination)
            journal = Path(directory) / "localization"
            journal.mkdir()
            if (not delta or incremental) and run.CANDIDATE.name not in callbacks and rigidity is not None:
                for source in (run.CHECKPOINTS / "localization").glob("*.json.gz"):
                    run.require(source.is_file() and not source.is_symlink(), "invalid candidate journal file")
                    os.link(source, journal / source.name)
            manifest = Path(directory) / MANIFEST.name
            progress_manifest = master.write_manifest(snapshot, manifest)
            if delta:
                previous_path = (packed_checkpoint if incremental and packed_checkpoint.exists()
                                 else RESULTS/"sha256_verified_partial_inventory.json")
                previous = json.loads(previous_path.read_text())
                if reuse_manifest is not None:
                    pinned = json.loads(Path(reuse_manifest).read_text())
                    run.require(pinned["algorithm"]=="sha256" and
                                all(previous["archives"].get(k)==v for k,v in pinned["archives"].items()),
                                "pinned manifest is not a subset of the previously verified inventory")
                    previous["archives"] = pinned["archives"]
                    previous["verified_fragment_floors"] = {
                        k:v for k,v in previous.get("verified_fragment_floors",{}).items() if k in pinned["archives"]}
                run.require(previous["algorithm"]=="sha256" and
                            all(progress_manifest["archives"].get(k)==v for k,v in previous["archives"].items()),
                            "the previously replayed archive inventory changed")
                reused = {k:v for k,v in previous["archives"].items() if k.startswith("exclusion/")}
                for name in reused:
                    callbacks[name] = lambda path,audit: {"reused_from_verified_inventory":True}
                if previous_path==packed_checkpoint and (reuse_manifest is None or run.CANDIDATE.name in previous["archives"]):
                    reused_location = previous["localization"]
                    run.require(previous["scope"]=="verified_packed_snapshot" and run.CANDIDATE.name in previous["archives"]
                                and reused_location["open_leaves"]==0 and reused_location["localized_leaves"]>0
                                and reused_location["reference_orbits_ordered"]==1,
                                "unverified packed localization checkpoint")
                    callbacks[run.CANDIDATE.name] = lambda path,audit: reused_location
                    # The packed candidate already replayed these exact rounds.
                    # The cold partial and final seal still run every callback.
                    for name in previous["archives"]:
                        if name.startswith("candidate_extent_") and name.endswith(".json.gz"):
                            callbacks[name] = lambda path,audit: {"reused_from_verified_inventory":True}
                            reused_auxiliary.add(name)
                    cached_fragment_root = snapshot
                    cached_fragment_floors = previous.get("verified_fragment_floors",{})
                    run.require(all(name in previous["archives"] and name.startswith("moment_fragment_") for name in cached_fragment_floors),
                                "cached fragment lower bound lacks its verified archive")
                    reused_auxiliary.update(cached_fragment_floors)
            audit = master.verify_all(snapshot, manifest, callbacks, [(run.POTENTIAL, run.D)])
            if (not delta or incremental) and run.CANDIDATE.name not in callbacks and rigidity is not None:
                print("partial archive replay finished; verifying frozen localization journal", flush=True)
                prefix_location = replay_localization_prefix(run, instance, setup, rigidity, journal,
                                                             earlier_prefix["files"] if incremental else None)
                if prefix_location is not None and not incremental:
                    prefix_inventory = {
                        "status":"verified_prefix","journal_nodes":prefix_location["nodes"],
                        "files":{p.name:sha256(p.read_bytes()).hexdigest() for p in journal.glob("*.json.gz")},
                        "premises":{p.name:sha256(p.read_bytes()).hexdigest()
                                    for p in (run.SETUP,run.RIGIDITY,run.RIGIDITY_EXTENSION) if p.exists()}}
                    write_report(run.CHECKPOINTS/"candidate_prefix_inventory.json",prefix_inventory)
    else:
        if seal:
            with TemporaryDirectory(dir=RESULTS) as directory:
                staged = Path(directory) / MANIFEST.name
                master.write_manifest(run.ARCHIVES, staged)
                audit = master.verify_all(run.ARCHIVES, staged, callbacks, [(run.POTENTIAL, run.D)])
                # Publish only the inventory that completed every exact replay.
                if MANIFEST.exists():
                    run.require(MANIFEST.read_bytes() == staged.read_bytes(), "existing seal differs")
                else:
                    os.link(staged, MANIFEST)
        else:
            audit = master.verify_all(run.ARCHIVES, MANIFEST, callbacks, [(run.POTENTIAL, run.D)])

    run.require({int(mask) for mask in deletions} == claimed_deletions, "deletion coverage differs")
    run.require({int(mask) for mask in cap_deletions} == claimed_caps, "cap coverage differs")
    stages = dict.fromkeys(("subcluster_deletion", "capped_subclusters", *run.STAGES), 0)
    stages.update(Counter(exclusions.values()))
    stages["subcluster_deletion"] = len(deletions)
    stages["capped_subclusters"] = len(claimed_caps - exclusions.keys())
    location = audit["replays"].get(run.CANDIDATE.name, prefix_location)
    assert_no_clarabel()
    run.require(not any(name.split(".")[0] in ("cvxopt","dsdp","scs") for name in sys.modules), "proposal solver imported during replay")
    if delta:
        complete = False
    report = {
        "status": "verified" if complete else "partial", **replay_environment(),
        "total_failures": audit["total_failures"],
        "U_8": str(run.UPPER), "L_8_proved": location["energy"][0] if complete else None,
        "witness_energy": setup["witness_energy"], "prior_bounds": setup["prior_bounds"],
        "r_min": str(instance.r_min), "D_8": str(instance.diameter), "tau": str(run.TAU),
        "support_r_min": str(support_cut) if support_cut is not None else None,
        **census_details, "candidate_mask": candidate, "noncandidate_stages": stages,
        "noncandidate_excluded": sum(stages.values()), "noncandidate_open": missing,
        "localization": location,
        "symmetric_orbit_audits": {name: info["orbit_audit"] for name, info in audit["replays"].items()
                                   if "orbit_audit" in info},
        "reference_orbits_ordered": location["reference_orbits_ordered"] if location else None,
        "global_optimality_proved": complete, "uniqueness_proved": complete,
        "R_max": rigidity["R_max"] if rigidity else None,
        "Krawczyk_contraction": rigidity["krawczyk"]["contraction_inf"] if rigidity else None,
        "sha256_manifest_count": audit["sha256_verified"],
        "row_soundness": audit["row_soundness"], "separation_identities": audit["separation_identities"],
        "archive_box_audit": audit["archive_box_audit"], "threads": audit["threads"],
        "subclusters": audit["replays"].get(run.TABLES.name),
        "capped_subclusters": audit["replays"].get(run.CAPS.name),
        "replay_wall_seconds": monotonic() - started, "peak_rss_kib": getrusage(RUSAGE_SELF).ru_maxrss,
    }
    if delta:
        prior_masks = {int(Path(name).name.split(".")[0]) for name in reused}
        previous_open = required-claimed_deletions-claimed_caps-prior_masks
        report.update(prior_noncandidate_open=sorted(previous_open),
                      newly_excluded=sorted(previous_open-set(missing)))
    if incremental:
        prior_nodes = reused_location["nodes"] if reused_location is not None else earlier_prefix["journal_nodes"]
        report.update(status="partial",verification_mode="incremental",
                      reused_exclusion_archives=len(reused),reused_localization_archive=reused_location is not None,
                      reused_auxiliary_archives=len(reused_auxiliary),
                      freshly_replayed_archives=audit["sha256_verified"]-len(reused)-len(reused_auxiliary)-int(reused_location is not None),
                      prior_verified_candidate_nodes=prior_nodes,additional_candidate_nodes=location["nodes"]-prior_nodes)
        write_report(PROGRESS_MANIFEST,progress_manifest)
        write_report(PROGRESS,report)
        write_report(RESULTS/"symmetric_incremental_report.json",report)
        if run.CANDIDATE.name in progress_manifest["archives"] and location["open_leaves"]==0:
            floors = {name:str(stats["lower"]) for name,stats in audit["replays"].items()
                      if name.startswith("moment_fragment_") and stats.get("lower") is not None}
            write_report(packed_checkpoint,dict(progress_manifest,scope="verified_packed_snapshot",localization=location,
                                                verified_fragment_floors=floors))
        print(json.dumps(report,sort_keys=True),flush=True)
        return
    if delta:
        report.update(status="verified_exclusion_delta", reused_exclusion_archives=len(reused),
                      freshly_replayed_archives=audit["sha256_verified"]-len(reused),
                      candidate_prefix_replayed=False)
        write_report(RESULTS/"sha256_symmetric_delta_manifest.json",progress_manifest)
        write_report(RESULTS/"symmetric_delta_report.json",report)
        print(json.dumps(report,sort_keys=True),flush=True)
        return
    if partial_allowed:
        write_report(PROGRESS_MANIFEST, progress_manifest)
    write_report(PROGRESS if partial_allowed else REPORT, report)
    print(json.dumps(report, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--seal", action="store_true", help="seal and replay a complete archive inventory")
    mode.add_argument("--partial", action="store_true", help="report which available proofs replay")
    mode.add_argument("--incremental",action="store_true",help="refresh partial progress by replaying both archive and localization additions")
    mode.add_argument("--candidate-tail",action="store_true",help="replay additions to a previously verified localization prefix")
    mode.add_argument("--delta",action="store_true",help="replay new exclusion proofs against the prior verified partial inventory")
    mode.add_argument("--moment", type=int, nargs=2, metavar=("SIZE", "MASK"),
                      help="verify one closed or checkpointed moment bound and its geometric identities")
    mode.add_argument("--tree-prefix",metavar="CHECKPOINT",help="independently replay reachable proofs in one unfinished colored tree")
    parser.add_argument("--intersect-tree",metavar="CHECKPOINT",help="intersect two replayed open covers up to all graph automorphisms")
    parser.add_argument("--moment-record",metavar="CHECKPOINT",help="replay this particular checkpoint for the specified moment graph")
    parser.add_argument("--reuse-verified-fragments",action="store_true",help="reuse SHA-matched fragment dependencies for a moment or tree-prefix replay")
    parser.add_argument("--reuse-manifest",metavar="MANIFEST",help="limit incremental reuse to the hashes in this earlier verified manifest")
    parser.add_argument("--replay-child", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.intersect_tree and not args.tree_prefix:
        parser.error("--intersect-tree requires --tree-prefix")
    if args.moment_record and not args.moment:
        parser.error("--moment-record requires --moment")
    if args.reuse_verified_fragments and not (args.moment or args.tree_prefix):
        parser.error("--reuse-verified-fragments requires --moment or --tree-prefix")
    if args.reuse_manifest and not args.incremental:
        parser.error("--reuse-manifest requires --incremental")
    if args.replay_child:
        # An intersection replay can publish an exclusion or a new frontier.
        with computation_phase(replaying=True,slots=3 if args.intersect_tree else 1):
            replay(args.seal, args.partial, args.moment, args.delta, args.candidate_tail,args.incremental,args.tree_prefix,args.intersect_tree,
                   args.moment_record,args.reuse_verified_fragments,args.reuse_manifest)
        return
    command = [sys.executable, "-B", "-S", str(Path(__file__).resolve()), "--replay-child"]
    if args.seal:
        command.append("--seal")
    if args.partial:
        command.append("--partial")
    if args.delta:
        command.append("--delta")
    if args.candidate_tail:
        command.append("--candidate-tail")
    if args.incremental:
        command.append("--incremental")
    if args.moment:
        command.extend(["--moment", *map(str,args.moment)])
    if args.moment_record:
        command.extend(["--moment-record",args.moment_record])
    if args.tree_prefix:
        command.extend(["--tree-prefix",args.tree_prefix])
    if args.intersect_tree:
        command.extend(["--intersect-tree",args.intersect_tree])
    if args.reuse_verified_fragments:
        command.append("--reuse-verified-fragments")
    if args.reuse_manifest:
        command.extend(["--reuse-manifest",args.reuse_manifest])
    subprocess.run(command, env=os.environ | THREADS, check=True)


if __name__ == "__main__":
    main()
