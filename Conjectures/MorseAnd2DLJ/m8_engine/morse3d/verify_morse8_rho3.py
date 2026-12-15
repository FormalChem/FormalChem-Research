"""Replay the rho=3 Morse octamer certificates using integer and rational interval arithmetic.

A feasible witness bounds the sublevel containing all global minimizers.
After pinning one vertex, its diameter bound gives compactness. The strict
collision budget makes every minimizer stationary, so the separation cover
and the force identities apply. The graph census checks the labeled mass
through its exact weak-edge cap. Only complete exclusion and localization
coverages identify the critical orbit as the unique global orbit modulo
vertex relabeling, translation, rotation and reflection.
"""

import argparse
from collections import Counter
from collections.abc import Mapping
from contextlib import ExitStack, contextmanager
from fractions import Fraction as F
from functools import partial
from itertools import combinations
import math
import os
from pathlib import Path
from resource import RLIMIT_AS, RUSAGE_SELF, getrlimit, getrusage, setrlimit
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
import json
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results_m8_rho3"
MANIFEST = RESULTS / "sha256_manifest.json"
REPORT = RESULTS / "master_morse8_rho3_report.json"
PROGRESS = RESULTS / "progress_morse8_rho3_report.json"
PROGRESS_MANIFEST = RESULTS / "sha256_progress_manifest.json"
THREADS = dict.fromkeys(("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                         "RAYON_NUM_THREADS"), "1")


class NoClarabel:
    def find_spec(self, fullname, path=None, target=None):
        if fullname.partition(".")[0] in ("clarabel","cvxopt","dsdp","scipy"):
            raise ImportError(f"solver import forbidden during exact replay: {fullname}")


EXP_CALLS = 0

def forbid_exp(*args, **kwargs):
    global EXP_CALLS
    EXP_CALLS += 1
    raise RuntimeError("exact Morse replay requires Interval.exp")


def write_report(path, report):
    with TemporaryDirectory(dir=RESULTS) as directory:
        stage = Path(directory) / path.name
        stage.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        os.replace(stage, path)


def base_bounds(run, master):
    from hashlib import file_digest
    def digest(path):
        with path.open("rb") as stream:
            return file_digest(stream, "sha256").hexdigest()
    # Immutable identities of the previously replayed M5, M6 and sealed M7 proofs.
    floors = {4: F(-6)}
    for n, expected in ((5, "7c7a61fce99889e05ea3cbdf657ff1903e16996368818254d7baab16225fc566"),
                        (6, "b13f07b8d58fbf8669c1a3842dc634881e4f7e5e80ec54ced4271f0e687e424e")):
        import gzip
        archive = HERE / f"results_base/rho3/M{n}/candidate.json.gz"
        run.require(digest(archive) == expected, "base certificate differs")
        with gzip.open(archive, "rt") as stream:
            row = json.loads(stream.readline())["base_case"]
            run.require((row["rho"], row["n"]) == (3, n), "wrong base cluster")
            floors[n] = F(row["L"])
    directory = HERE / "results_m7_rho3"
    manifest = directory / "sha256_manifest.json"
    run.require(digest(manifest) == "32b1047af9a939b827c8c40b0411ca6d9a60b6e3b6f28f8929333e31f967923f",
                "M7 proof inventory differs from the sealed proof")
    hashes = master.verify_manifest(directory / "archives", manifest)
    report = json.loads((directory / "master_morse7_rho3_report.json").read_text())
    run.require(report["status"] == "verified" and report["uniqueness_proved"] is True
                and report["total_failures"] == 0 and report["open_non_candidate"] == []
                and report["localization"]["open_leaves"] == 0
                and len(hashes) == report["sha256_verified"], "unsealed M7 result")
    ball = run.read_json(directory / "archives/rigidity.json.gz")
    floors[7] = run.base.round_down(run.base.critical_energy(ball["krawczyk"], run.POTENTIAL).bounds()[0])
    run.require(floors[7] == F(report["L_7_proved"]) and floors == run.LOWER
                and {str(n): str(floors[n]) for n in (5, 6)} == report["replayed_base_bounds"],
                "induction bounds differ from the proved inputs")
    return floors, {"M5":1, "M6":1, "M7":len(hashes)}


def threshold_examples(run, setup):
    # Upper witnesses on two non-candidate graph domains. Check the virial
    # explicitly so these examples cannot be mistaken for stationary energies.
    x = [tuple(map(F,point)) for point in setup["witness"]]
    e = next(i for i in range(run.EDGE_COUNT) if setup["candidate"]>>i&1)
    a,b = run.census.edges(run.N)[e]
    y = x.copy()
    for i,j in ((a,b),(b,a)):
        y[i] = tuple(v+(w-v)/80 for v,w in zip(x[i],x[j],strict=True))
    contracted = [tuple(v*F(489,500) for v in point) for point in x]
    answer = {}
    reference_lower = run.base.critical_energy(run.read_json(run.RIGIDITY)["krawczyk"],run.POTENTIAL).bounds()[0]
    for name,points in (("one_pair",y),("uniform",contracted)):
        mask = run.base.witness_mask(points,run.POTENTIAL,run.TAU)
        canonical = run.census.canonical(run.N,mask)[0]
        run.require(canonical != setup["candidate"],"threshold example remains in candidate graph")
        q = list(map(run.Interval.rational,run.loc._exact_q(points)))
        energy = sum(run.POTENTIAL.energy_interval(d) for d in q).bounds()
        virial = sum(run.POTENTIAL.virial_interval(d) for d in q).bounds()
        run.require(virial[0]>0 or virial[1]<0,"example stationarity unresolved")
        answer[name] = {"canonical_mask":canonical,"weak_edges":mask.bit_count(),
                        "U":str(F((energy[1]*10**9).__ceil__(),10**9)),
                        "energy_gap_upper_to_reference":str(F(((energy[1]-reference_lower)*10**9).__ceil__(),10**9)),
                        "virial":list(map(str,virial)),"stationary":False}
    return answer


def all_strong_seven_witness(run,instance):
    import run_morse7_rho3 as seven
    points=seven.read_archive(seven.SETUP)["witness"]
    child=run.replace(instance,n=7,is_stationary=False)
    q=run.loc._exact_q([tuple(map(F,p)) for p in points])
    run.require(run.base.witness_mask(points,run.POTENTIAL,run.TAU)==0 and
                all(a<=v<=b for (a,b),v in zip(run.sdp.initial_box(child,0),q,strict=True)),
                "heptamer witness outside all-strong fragment support")
    energy=sum(run.POTENTIAL.energy_interval(run.Interval.rational(v)) for v in q).bounds()
    return {"mask":0,"energy_upper":str(energy[1]),"gap_to_L7_upper":str(energy[1]-run.LOWER[7])}


def replay_setup(run, setup):
    require = run.require
    require((F(setup["U_8"]), F(setup["tau"])) == (run.UPPER, run.TAU), "invalid census premises")
    instance = run.instance_from_setup(setup)
    points, mask = setup["witness"], setup["candidate"]
    require(len(points) == 8 and all(len(p) == 3 for p in points), "incorrect witness dimensions")
    witness = run.loc.certify_witness(points, run.POTENTIAL, run.UPPER)
    require(run.base.witness_mask(points, run.POTENTIAL, run.TAU) == mask
            and run.census.canonical(8, mask)[0] == mask, "incorrect witness graph")
    collision = run.POTENTIAL._radial_energy(run.Interval.rational(0)).bounds()[0]
    require(collision - 27 > run.UPPER, "sublevel includes a collision")
    limit = run.base.weak_edge_limit(8, run.UPPER, run.TAU)
    require(setup["weak_edge_limit"] == limit, "weak-edge budget differs")
    graphs = tuple(run.census.Graph(*row) for row in setup["census"])
    mass = run.census.verify_census(8, limit, graphs)
    survivors, deletions = run.census.filter_by_deletion(8, graphs, run.TAU, run.UPPER, run.LOWER)
    masks = tuple(g.mask for g in survivors)
    require(mask in masks and setup["base_deletions"] == run.base.deletion_json(deletions),
            "base deletion coverage differs")
    return instance, masks, {"witness_energy": list(map(str, witness.bounds())), "burnside_mass": list(mass),
                             "raw_graphs": len(graphs), "base_deletions": len(deletions),
                             "surviving_graphs": len(masks)}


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
    from collections import Counter
    gauge, target, critical, _ = local = run.loc._replay_krawczyk(rigidity["krawczyk"], run.POTENTIAL)
    run.require(len(run.loc._ordered_actions(root, run.POTENTIAL, local)) == 1, "ordered orbit count differs")
    points = gauge.points(critical)
    q = run.loc._q(points)
    edges = run.census.edges(8)
    def volume(vertices):
        a, *others = [points[i] for i in vertices]
        x, y, z = [tuple(v-u for v,u in zip(p,a,strict=True)) for p in others]
        return run.loc._dot(x, run.loc._cross(y,z))
    anchor = next(v for v in combinations(range(8),4) if volume(v).lo > 0 or volume(v).hi < 0)
    signs = Counter()
    for action in run.census.automorphisms(8, root.weak_mask):
        permuted = tuple(q[e] for e in action)
        if any(a.lo > b.hi or b.lo > a.hi for a,b in zip(q,permuted,strict=True)):
            continue
        run.require(run.loc._contains(target, run.loc.chart_enclosure(permuted, gauge)),
                    "unresolved isometry")
        permutation = [set.intersection(*(set(edges[action[e]]) for e,p in enumerate(edges) if i in p)).pop()
                       for i in range(8)]
        orientation = volume(anchor) * volume(tuple(permutation[i] for i in anchor))
        run.require(orientation.lo > 0 or orientation.hi < 0, "unresolved determinant")
        order, power = 1, permutation[:]
        while power != list(range(8)):
            power = [permutation[i] for i in power]
            order += 1
        signs[1 if orientation.lo > 0 else -1, order] += 1
    # Proper subgroup D2, two improper fourfold rotations and two mirror planes.
    run.require(signs == {(1,1):1, (1,2):3, (-1,4):2, (-1,2):2}, "critical group differs from D2d")
    faces = []
    for triple in combinations(range(8),3):
        sides = [volume((*triple,i)) for i in range(8) if i not in triple]
        if all(s.lo>0 for s in sides) or all(s.hi<0 for s in sides):
            faces.append(triple)
        else:
            run.require(any(s.lo>0 for s in sides) and any(s.hi<0 for s in sides),
                        "convex hull facet unresolved")
    incidences = Counter(edge for f in faces for edge in combinations(f,2))
    degrees = Counter(i for e in incidences for i in e)
    run.require(len(faces)==12 and len(incidences)==18 and set(incidences.values())=={2}
                and sorted(degrees.values()) == [4]*4+[5]*4, "unexpected hull combinatorics")
    return {"point_group":"D2d", "symmetry_order":sum(signs.values()),"triangular_hull_faces":faces,
            "hull_degree_sequence":sorted(degrees.values())}


class ArchivedReceipt(Mapping):
    """Keep an indexed proof on disk until the localization verifier requests it."""

    def __init__(self, fields, stream, offset, length):
        self.fields, self.stream = fields, stream
        self.offset, self.length = offset, length

    def __iter__(self):
        yield from self.fields
        yield "proof"

    def __len__(self):
        return len(self.fields)+1

    def __getitem__(self, key):
        if key != "proof":
            return self.fields[key]
        self.stream.seek(self.offset)
        return json.loads(self.stream.read(self.length))["receipt"]["proof"]


@contextmanager
def indexed_localization_tree(run, path):
    with TemporaryDirectory(dir=RESULTS) as directory, (Path(directory)/"receipts.jsonl").open("w+b") as data:
        with run.gzip.open(path,"rb") as source:
            header=json.loads(source.readline())
            archive=run.CertArchiveSpec.from_json(header["archive"])
            run.require(archive.kind=="localization" and archive.node_count>0,"invalid localization archive")
            nodes,receipts=[],{}
            for raw in source:
                run.require(len(nodes)<archive.node_count,"extra localization archive record")
                record=json.loads(raw)
                node=record["node"]
                nodes.append(node)
                key=node.get("certificate")
                if key is None:
                    run.require("receipt" not in record,"unexpected localization receipt")
                    continue
                run.require(key not in receipts,"duplicate localization receipt")
                receipt=record["receipt"]
                if "proof" in receipt:
                    del receipt["proof"]
                    receipts[key]=ArchivedReceipt(receipt,data,data.tell(),len(raw))
                    data.write(raw)
                else:
                    receipts[key]=receipt
                del raw,record
        run.require(len(nodes)==archive.node_count,"incomplete localization archive")
        yield dict(header,nodes=nodes,receipts=receipts)


def replay_localization(run, instance, setup, rigidity, path, audit):
    with indexed_localization_tree(run,path) as tree:
        extended = tree["rigidity"]
        run.require(extended["krawczyk"] == rigidity["krawczyk"]
                    and F(extended["R_max"]) >= F(rigidity["R_max"]),
                    "localization rigidity changes the certified stationary reference")
        root = run.candidate_root(instance, setup["candidate"], setup["witness"])
        summary = run.loc.verify_localization_tree(
            root, run.POTENTIAL, tree, force_rows=run.sdp, model_for_box=run.candidate_model,
            replay=partial(run.replay_candidate_dual,audit=audit,moment_check=partial(replay_sextic_cell,run)))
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


def replay_localization_prefix(run, instance, setup, rigidity, *, archive=None, audit=None,verified_ids=()):
    directory = run.CHECKPOINTS / "localization"
    context = directory / "premises.json.gz"
    if archive is None and not context.is_file():
        return None
    root = run.candidate_root(instance, setup["candidate"], setup["witness"])
    expected = {"instance": run.branch._instance_json(instance), "mask": root.weak_mask,
                "order": [list(pair) for pair in root.order], "rigidity": rigidity}
    premises = run.read_json(context) if archive is None else archive["premises"]
    run.require(premises == expected,
                "candidate journal premise differs")
    extended = (archive["rigidity"] if archive is not None else
                run.read_json(run.RIGIDITY_EXTENSION) if run.RIGIDITY_EXTENSION.is_file() else rigidity)
    run.require(extended["krawczyk"] == rigidity["krawczyk"]
                and F(extended["R_max"]) >= F(rigidity["R_max"]),
                "candidate journal extension changes the stationary reference")
    _, refs, local = run.loc._root_references(root, extended, run.POTENTIAL)
    run.require(len(refs) == 1, "multiple ordered reference orbits")
    paths = ({int(k):v for k,v in archive["nodes"].items()} if archive is not None else
             {int(path.name.removesuffix(".json.gz")): path for path in directory.glob("[0-9]*.json.gz")})
    if archive is not None:
        run.require({str(k) for k in paths} == set(archive["nodes"]), "ambiguous prefix node keys")
    pending = [(0, root.box)]
    visited, closures = set(), Counter()
    open_ids = []
    leaf_types = {"excluded_energy": "dual", "excluded_farkas": "farkas",
                  "order_infeasible": "order_infeasible", "excluded_distance": "dual"}
    while pending:
        node_id, inherited = pending.pop()
        run.require(node_id not in visited, "repeated candidate journal node")
        visited.add(node_id)
        if node_id not in paths:
            open_ids.append(node_id)
            continue
        record = run.read_json(paths[node_id]) if archive is None else paths[node_id]
        if archive is not None and isinstance(record,Path):
            record=run.read_json(record)[str(node_id)]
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
        if node_id in verified_ids:
            # Only IDs read from digest-matched, previously replayed archives.
            closures[reported[0]]+=1
            continue
        if "objective" in receipt:
            kind = receipt["objective"]
            run.require(box is not None and reported[1] == 0, "invalid candidate journal objective")
            objective = run.loc._objective(root, box, refs, kind, 0, run.candidate_model, run.sdp)
            if verified_ids:
                print(f"candidate leaf {node_id} exact replay started",file=sys.stderr,flush=True)
            checked = run.replay_candidate_dual(kind,objective,receipt["proof"],audit=audit,moment_check=partial(replay_sextic_cell,run))
            if verified_ids:
                print(f"candidate leaf {node_id} dual reconstructed",file=sys.stderr,flush=True)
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
        # Release this subtree before expanding the next compressed receipt.
        del receipt, record
    run.require(set(paths) <= visited, "unreachable candidate journal records")
    localized = sum(closures[key] for key in ("krawczyk", "rigidity_ball", "gram_ball"))
    return {**verify_point_group(run, root, rigidity), "reference_orbits_ordered": len(refs),
            "R_max": extended["R_max"], "epsilon_max": extended["epsilon_max"],
            "D_max":extended["D_max"], "lambda_0":extended["lambda_0"],
            "energy": list(map(str, run.base.critical_energy(rigidity["krawczyk"], run.POTENTIAL).bounds())),
            "nodes": len(paths), "leaves": sum(closures.values()), "localized_leaves": localized,
            "excluded_leaves": sum(closures.values()) - localized, "open_leaves": len(open_ids),
            "open_leaf_ids":sorted(open_ids),
            "leaf_types": dict(closures)}


def audit_marginal_force(run,support,proof):
    from random import Random
    rows=proof.get("marginal_force",())
    if not rows:
        return 0
    rng=Random(8312)
    box=run.colored_support(support)
    pairs=run.census.edges(run.N)
    profiles=[dict(zip(sorted(set(box)),[tuple(map(F,p)) for p in row],strict=True)) for row in proof["profiles"]]
    checked=0
    for _ in range(3):
        x=[F(rng.randrange(1,1024),1024) for _ in box]
        q=[a+(b-a)*v for (a,b),v in zip(box,x,strict=True)]
        gamma=[run.POTENTIAL.gamma_interval(run.Interval.rational(v)) for v in q]
        for t,i,k,sign,centered,_ in rng.sample(rows,min(12,len(rows))):
            poly,coeff=run.marginal_force_row(box,i,k,profiles[t],sign,centered)
            exact=run.loc.ZERO
            ik=pairs.index(tuple(sorted((i,k))))
            for j in range(run.N):
                if i!=j:
                    e=pairs.index(tuple(sorted((i,j))))
                    jk=0 if j==k else q[pairs.index(tuple(sorted((j,k))))]
                    exact+=gamma[e]*(q[e]+q[ik]-jk)
            approx=sum(c*math.prod(v**((m>>(3*e))&7) for e,v in enumerate(x)) for m,c in poly.items())
            approx+=sum(c*v*g for c,v,g in zip(coeff,q,gamma,strict=True))
            run.require((sign*exact-approx).lo>=0,"marginal force row exceeds the projected field")
            checked+=1
    return checked


def replay_colored_cover(run,instance,mask,support,leaves,power):
    boxes=(run.orbit_mean_cells(mask,support,len(leaves),power,size=instance.n) if power is not None else
           ((box,None) for box in run.fixed_edge_cells(mask,support,len(leaves))))
    values=[]
    checks=0
    force_checks=0
    for (box,cell),leaf in zip(boxes,leaves,strict=True):
        dual=leaf["proof"]
        run.require("maximum_edge" not in dual and "order_products" not in dual,
                    "unexpected order constraint on fixed-edge cover")
        inspected=[]
        value=run.checked_cell_floor(instance,mask,box,cell,dual,inspect=lambda b,d:inspected.append((b,d)))
        force_checks+=sum(audit_marginal_force(run,b,d) for b,d in inspected)
        if cell is not None:
            orbit,a,b=cell
            rounded=run.colored_support(box)
            # Midcell and endpoint assignments, with two opposite shifts,
            # independently check the normalized polynomial and its sign.
            for center in (a,(a+b)/2,b):
                q=[center for _ in orbit]
                if len(q)>1:
                    shift=min(center-box[orbit[0]][0],box[orbit[0]][1]-center)/2
                    q[0]+=shift
                    q[1]-=shift
                normalized={e:(s-rounded[e][0])/(rounded[e][1]-rounded[e][0])
                            for e,s in zip(orbit,q,strict=True)}
                for kind,expected in (("orbit_mean_lower",center-a),("orbit_mean_upper",b-center),
                                      ("orbit_mean_window",(center-a)*(b-center))):
                    poly=run.orbit_mean_polynomial(rounded,cell,kind)
                    got=sum(c*math.prod(x**((k>>(3*e))&7) for e,x in normalized.items())
                            for k,c in poly.items())
                    run.require(got==expected>=0,"mean cell polynomial differs")
                    checks+=1
        run.require(value==F(leaf["floor"]),"fixed-edge cell floor differs")
        values.append(value)
    return values,checks,force_checks


def audit_spherical_packing(run,box):
    from random import Random
    rng=Random(8311)
    lo,hi=box[0]
    points=[[F(19,20)*F(v) for v in row] for row in run.read_json(run.SETUP)["witness"]]
    checks=0
    for _ in range(4):
        q=run.loc._exact_q([[v+F(rng.randrange(-8,9),4096) for v in row] for row in points])
        for t in (F(7,2),F(4),F(9,2),F(5),F(11,2),F(6)):
            coeff=run.sinc_majorant(lo,hi,t)
            signed=F(run.N)
            for i,v in enumerate(q):
                z=t*t*v
                terms=[(-z)**k/math.factorial(2*k+1) for k in range(22)]
                signed+=2*sum(terms)
                y=F(i,len(q)-1)
                z=t*t*(lo+(hi-lo)*y)
                upper=sum(c*y**k for k,c in enumerate(coeff))
                run.require(upper>=sum((-z)**k/math.factorial(2*k+1) for k in range(21)),
                            "radial majorant below Taylor upper bound")
                checks+=1
            run.require(signed>=0,"physical sphere average below zero")
    return {"radial_upper_bounds":checks,"physical_sphere_averages":24,"violations":0}


def audit_marginal_intervals(run,outer,parts):
    lo,hi=outer
    coeff=[F(v,7) for v in (1,-5,3,4,-2,1,-3)]
    checks=0
    for _,a,b in parts:
        local=run.subinterval_polynomial(coeff,outer,(a,b))
        for y in (F(0),F(1,3),F(1)):
            x=(a+(b-a)*y-lo)/(hi-lo)
            run.require(sum(c*y**j for j,c in enumerate(local))==sum(c*x**j for j,c in enumerate(coeff)),
                        "marginal polynomial changes on restricted interval")
            checks+=1
    return checks


def audit_subset_averages(run,tag):
    orbits=run.edge_orbits(tag)
    grouped={}
    for _,_,edges in run.induced(run.N,0,run.SIZES):
        counts=tuple(len(set(edges).intersection(o)) for o in orbits)
        grouped.setdefault(counts,[]).append(edges)
    checks=0
    for counts,sets in grouped.items():
        incidences=Counter(e for edges in sets for e in edges)
        for n,orbit in zip(counts,orbits,strict=True):
            run.require(all(incidences[e]*len(orbit)==len(sets)*n for e in orbit),
                        "averaged subcluster row has unequal orbit coefficients")
            checks+=len(orbit)
    return checks


def colored_orbit_audit(run,inst,mask,outer,*,geometry_lifts=False,packing=False,angular=False):
    from random import Random
    rng=Random(73000+mask)
    n=inst.n
    geom=run.moment_geometry(n)
    group=run.base.localization._graph_actions(n,mask)
    pairs=run.base.census.edges(n)
    m=len(pairs)
    box=run.colored_support(outer)
    require=run.base.require
    require(all(all(box[e]==box[p[e]] and (mask>>e&1)==(mask>>p[e]&1) for e in range(m))
                for p in group),"incompatible colored orbit")
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    def value(poly,x):
        return sum(c*math.prod(x[e]**((key>>(3*e))&7) for e in range(m) if (key>>(3*e))&7)
                   for key,c in poly.items())
    for _ in range(16):
        points=[[F(rng.randrange(-128,129),128) for _ in range(3)] for _ in range(n)]
        vectors=[[s-t for s,t in zip(points[i],points[j])] for i,j in pairs]
        q=[dot(v,v) for v in vectors]
        x=[(v-a)/(b-a) for v,(a,b) in zip(q,box)]
        i,j=rng.randrange(m),rng.randrange(m)
        d=dot(vectors[i],vectors[j])
        norm=q[i]*q[j]
        for kind,target in (("tensor",3*d*d-norm),("harmonic4",35*d**4-30*d*d*norm+3*norm**2)):
            require(value(geom.harmonic_kernel(box,kind,i,j),x)==target*geom.harmonic_scaling(kind),
                    "colored harmonic identity differs from Cartesian evaluation")
        high = {"harmonic3":5*d**3-3*d*norm, "harmonic5":63*d**5-70*d**3*norm+15*d*norm**2,
                "harmonic6":231*d**6-315*d**4*norm+105*d**2*norm**2-5*norm**3}
        for kind,target in (high.items() if n==run.N or angular else ()):
            require(value(run.exterior_kernel(box,kind,i,j),x)==target*(2*4096)**run.exterior_degree(kind),
                    "higher harmonic differs from physical evaluation")
        if angular:
            require(value(run.exterior_kernel(box,"direction",i,j),x)==8192*d,
                    "directed Gram differs from Cartesian product")
            a,b=pairs[i]
            axis=vectors[i]
            plane=[v for v in range(n) if v not in (a,b)]
            v,w=rng.sample(plane,2)
            normal=[run.loc._cross(axis,[pv-pa for pv,pa in zip(p,points[a])]) for p in points]
            expected=2*dot(normal[v],normal[w])**2-dot(normal[v],normal[v])*dot(normal[w],normal[w])
            require(value(run.exterior_kernel(box,"plane_tensor",v,w,i),x)==8192**4*expected,
                    "transverse harmonic differs from Cartesian evaluation")
        anchors=[tuple(a-b for a,b in zip(points[0],p,strict=True)) for p in points[1:]]
        area=[run.loc._cross(a,b) for a,b in combinations(anchors,2)]
        volumes=[dot(a,run.loc._cross(b,c)) for a,b,c in combinations(anchors,3)]
        if geometry_lifts:
            for kind,physical in (("triangle_area",dot(area[0],area[0])),("tetrahedron_volume",volumes[0]**2)):
                require(value(run.support_polynomial(box,(kind,())),x)==physical,
                        "simplex localizer differs from physical square")
            y=[F(rng.randrange(1025),1024) for _ in pairs]
            for family,pair in (("edge_pair_adjacent",(0,2)),("edge_pair_disjoint",(2,3))):
                for signs in ((0,0),(0,1),(1,1)):
                    u,v=y[0],y[pairs.index(pair)]
                    expected=(u if signs[0] else 1-u)*(v if signs[1] else 1-v)
                    require(value(run.support_polynomial(box,(family,signs)),y)==expected>=0,
                            "edge product localizer differs")
        for kind,dim,values in ((("area",2,area),("volume",3,volumes)) if n==run.N or angular else ()):
            a,b=rng.randrange(len(values)),rng.randrange(len(values))
            physical=dot(values[a],values[b]) if dim==2 else values[a]*values[b]
            require(value(run.exterior_kernel(box,kind,a,b),x)==physical*(2*4096)**dim,
                    "exterior minor differs from Cartesian evaluation")
        # Check nonnegativity of random Gram forms independently in Cartesian
        # coordinates. The vectors are formed before any averaging over labels.
        selected=rng.sample(range(m),4)
        weights=[F(rng.randrange(-8,9),4) for _ in selected]
        harmonic=[F(0),F(0)]
        for e,u in zip(selected,weights):
            for f,v in zip(selected,weights):
                d=dot(vectors[e],vectors[f])
                norm_product=q[e]*q[f]
                harmonic[0]+=u*v*(3*d*d-norm_product)
                harmonic[1]+=u*v*(35*d**4-30*d*d*norm_product+3*norm_product**2)
        require(min(harmonic)>=0,"physical harmonic Gram has a negative quadratic form")
        a,b=rng.randrange(n),rng.randrange(n)
        mean=[sum(col)/n for col in zip(*points)]
        centered=dot([v-m for v,m in zip(points[a],mean)],[v-m for v,m in zip(points[b],mean)])
        require(value(geom.harmonic_kernel(box,"center",a,b),x)==centered*geom.harmonic_scaling("center"),
                "colored centered Gram differs")
        rows=tuple(sorted(rng.sample(range(1,n),4)))
        cols=tuple(sorted(rng.sample(range(1,n),4)))
        require(value(geom.colored_minor(box,rows,cols),x)==0,"colored Gram minor differs")
        h=rng.choice(group)
        # Comparing multiplicities proves the relabeling identity for every
        # assignment of pair values, including the sampled physical cloud.
        require(Counter((p[i],p[j]) for p in group)==Counter((p[h[i]],p[h[j]]) for p in group),
                "colored orbit-average coefficients differ")
    return dict(configurations=16,automorphisms=len(group),harmonic_gram_forms=32,
                higher_kernel_entries=80 if n==run.N or angular else 0,geometry_localizers=128 if geometry_lifts else 0,
                spherical_packing=audit_spherical_packing(run,box) if packing else None,
                **({"angular_kernel_entries":32} if angular else {}),violations=0)



def audit_area_gram(run):
    from itertools import combinations_with_replacement
    from random import Random
    rng = Random(8308)
    pairs = run.census.edges(run.N)
    products = tuple(combinations_with_replacement(range(len(pairs)),2))
    cone = run.area_cone(tuple(range(len(products))))
    count = 0
    for _ in range(16):
        x = [tuple(F(rng.randrange(-15,16),8) for _ in range(3)) for _ in range(run.N)]
        q = run.loc._exact_q(x)
        w = [q[e]*q[f] for e,f in products]
        v = [tuple(a-b for a,b in zip(point,x[0],strict=True)) for point in x[1:]]
        areas = [run.loc._cross(a,b) for a,b in combinations(v,2)]
        for row,(a,b) in zip(cone.entries,combinations_with_replacement(areas,2),strict=True):
            run.require(row.rhs+sum(c*w[j] for j,c in row.terms.items())==4*run.loc._dot(a,b),
                        "exterior Gram differs from physical area vectors")
            count += 1
    return {"configurations":16,"entries":count,"violations":0}


def audit_local_gram(run,instance,setup):
    from random import Random
    rng = Random(8310)
    mask = setup["candidate"]
    model = run.sdp.make_model(instance,mask,is_stationary=True,symmetry=False,force_rows=True)
    cols = model.variables
    points = [tuple(map(F,p)) for p in setup["witness"]]
    q = run.loc._exact_q(points)
    actions = run.base.localization._graph_actions(run.N,mask)
    values = {}
    checks = 0
    for edge in range(run.EDGE_COUNT):
        gamma = run.POTENTIAL.gamma_interval(run.Interval.rational(q[edge])).midpoint().bounds()[0]
        for f,other in enumerate(q):
            values[cols["s"][f]] = other
            idx = run.sdp._lift_indices(run.EDGE_COUNT)[min(edge,f),max(edge,f)]
            values[cols["W"][idx]] = q[edge]*other
            values[run.gamma_product_column(model,edge,f)] = gamma*other
        weights = [rng.randrange(-4096,4097) for _ in range(run.N-1)]
        weights.append(-sum(weights))
        vector = [sum(w*p[k] for w,p in zip(weights,points,strict=True)) for k in range(3)]
        norm = run.loc._dot(vector,vector)/2**24
        for selector,(a,b,c) in enumerate(run.edge_localizers(model,edge)):
            h = a+b*q[edge]+c*gamma
            row = run.local_gram_row(model,edge,selector,weights)
            run.require(h>=0 and sum(v*values[i] for i,v in row.terms.items())-row.rhs == -h*norm,
                        "localized Gram differs from its Cartesian product")
            checks += 1
        run.require(all(model.box[edge]==model.box[p[edge]] for p in actions),
                    "candidate edge support changes under relabeling")
    return {"cartesian_products":checks,"automorphisms":len(actions),"violations":0}


def audit_force_field(run,setup):
    x = [tuple(map(F,p)) for p in setup["witness"]]
    pairs = run.census.edges(run.N)
    q = [run.Interval.rational(s) for s in run.loc._exact_q(x)]
    field = run.force_field(q,False)
    vector = [[run.Interval.rational(0) for _ in range(3)] for _ in x]
    for d,(i,j) in zip(q,pairs,strict=True):
        gamma=run.POTENTIAL.gamma_interval(d)
        for k,(a,b) in enumerate(zip(x[i],x[j],strict=True)):
            weight=gamma*(a-b)
            vector[i][k]+=weight
            vector[j][k]-=weight
    checks=0
    for i in range(run.N):
        for k in range(run.N):
            if i==k:
                continue
            difference=tuple(a-b for a,b in zip(x[i],x[k],strict=True))
            residual=field[checks]-2*run.loc._dot(vector[i],difference)
            run.require(residual.lo<=0<=residual.hi,"squared-distance force projection differs")
            checks+=1
    return {"force_projections":checks,"violations":0}


def audit_secant_ball(run,limit,theta):
    from random import Random
    rng=Random(8391)
    _,_,data,radius_sq,error=run.secant_weights(limit)
    deviation=(run.Interval.rational(limit).sqrt()+run.Interval.rational(error).sqrt()).bounds()[1]
    checks=0
    for _ in range(8):
        h=[[F(rng.randrange(-32,33),32768) for _ in range(3)] for _ in range(run.N)]
        run.require(sum(x*x for row in h for x in row)<radius_sq,"audit displacement exceeds radius")
        for i,j,edge,slope,b in data:
            z=[a-c for a,c in zip(h[i],h[j],strict=True)]
            y=run.loc._dot(z,z)
            if not y:
                continue
            projection=run.loc._dot(edge,z)
            q=run.loc._dot(edge,edge)
            dq=2*projection+y
            run.require(dq.magnitude()<=deviation*(1<<160),"audit exceeds squared-distance support")
            derivative=run.POTENTIAL.radial_hessian_intervals(q)[0]/2
            gain=run.POTENTIAL.energy_interval(q+dq)-run.POTENTIAL.energy_interval(q)-2*derivative*projection
            sign=1 if b>=0 else -1
            lower=(slope+2*radius_sq*b*(1-sign/theta))*y+4*b*(1-sign*theta)*projection.square()
            run.require((gain-lower).lo>=0,"secant quadratic exceeds pair energy remainder")
            checks+=1
    return {"pair_remainders":checks,"violations":0}


def audit_transverse_ball(run,setup):
    from random import Random
    rng=Random(8392)
    x=run.loc._center([tuple(map(F,p)) for p in setup["witness"]])
    mm=run.loc._matmul
    tr=run.loc._transpose
    gram=mm(x,tr(x))
    P=mm(mm(x,run.loc.inverse3(mm(tr(x),x))),tr(x))
    Q=[[F(i==j)-F(1,run.N)-P[i][j] for j in range(run.N)] for i in range(run.N)]
    reference=run.loc._exact_q(x)
    for _ in range(8):
        y=run.loc._center([[v+F(rng.randrange(-8,9),256) for v in row] for row in x])
        dq=[a-b for a,b in zip(run.loc._exact_q(y),reference,strict=True)]
        dG=[[a-b for a,b in zip(row,col,strict=True)] for row,col in zip(mm(y,tr(y)),gram,strict=True)]
        for A,B in ((P,Q),(Q,Q)):
            form=run.projected_distance_form(A,B)
            lifted=sum(v*w*form[i][j] for i,v in enumerate(dq) for j,w in enumerate(dq))
            direct=sum(z*z for row in mm(mm(A,dG),B) for z in row)
            run.require(lifted==direct,"projected squared-distance form differs from Cartesian Gram")
    return {"projected_gram_forms":16,"violations":0}


def audit_radial_rigidity(run,row):
    """Evaluate the radial Taylor lower form directly on Cartesian displacements."""
    from random import Random
    rng=Random(390)
    radius,theta=F(row["radius"]),F(row["theta"])
    root=run.candidate_reference()[2]
    points=root[0].points(root[2])
    checks=0
    for _ in range(8):
        h=[[F(rng.randint(-16,16)) for _ in range(3)] for _ in points]
        norm=run.Interval.rational(sum(t*t for v in h for t in v)).sqrt().bounds()[1]
        h=[[t*radius/norm for t in v] for v in h]
        top=set(sorted(range(run.N),key=lambda i:sum(t*t for t in h[i]),reverse=True)[:2])
        for e,(i,j) in enumerate(run.census.edges(run.N)):
            k=len(top.intersection((i,j)))
            m=F(2) if "ordered_pairs" not in row or k==2 else F(3,2) if k else F(1)
            _,_,data=run.radial_curvatures(radius,m)
            _,_,edge,q,slope,b=data[e]
            z=[x-y for x,y in zip(h[i],h[j],strict=True)]
            dz=sum(t*t for t in z)
            run.require(dz<=m*radius**2,"Cartesian displacement outside radial case")
            hproj=run.loc._dot(edge,z)/q.sqrt()
            moved=sum((x+t).square() for x,t in zip(edge,z,strict=True))
            change=run.POTENTIAL.energy_interval(moved)-run.POTENTIAL.energy_interval(q)
            linear=2*slope*run.loc._dot(edge,z)
            sign=1 if b>=0 else -1
            # The actual pair comparison uses the enclosed reciprocal, also
            # when the Young correction is negative.
            rhs=slope*dz+b*(1-sign*theta)*hproj.square()+q.reciprocal()*(b*(1-sign/theta)*dz*m*radius**2/4)
            if dz:
                run.require((change-linear-rhs).lo>=0,"radial Taylor lower form exceeds Cartesian energy")
            else:
                run.require(change.lo<=0<=change.hi and rhs.lo==rhs.hi==0,"zero radial displacement differs")
            checks+=1
    return {"cartesian_pairs":checks,"violations":0}


def replay_fragment_cover(run,instance,path,audit):
    cap,cells=run.heptamer_cover_cells(instance,path,True,audit)
    return {"low_energy_cells":len(cells),"energy_ceiling":str(cap),"nonstationary":True}


def replay_sextic_cell(run,instance,physical,cell,leaf,inherited_profile=None):
    # A transferred proposal has no special replay privileges. All sparse
    # localizers must belong to actual square blocks on the receiving box.
    proof=leaf.get("moment",{})
    local={name for name in proof.get("localizers",{}) if name.startswith(run.CELL_LOCALIZERS)}
    used={b["kind"] for b in proof.get("squares",[]) if b["kind"].startswith(run.CELL_LOCALIZERS)}
    run.require(local==used,"unattached sparse localizer or missing coefficients")
    return run.sextic_leaf_value(instance,physical,cell,leaf,inherited_profile,
                                 audit_marginals=partial(audit_marginal_intervals,run))


def replay_projected_root(run,instance,mask,bounds,row,audit,*,exclusion):
    from verify_morse8_rho6 import colored_orbit_audit as projected_orbit_audit
    graph,box,floor = run.check_projected_moment(instance,mask,bounds,row,audit=audit)
    run.require((floor is None or floor>instance.U)==exclusion,"wrong projected root scope")
    result = {"lower":row["floor"],"coordinate_duals":len(row.get("stationary_extents",()))}
    if box is not None:
        result.update(projected_orbit_audit(run.projected_engine(),instance,graph,box))
    return result


def replay_partition(run,instance,mask,mode,bounds,tree,audit,*,allow_prefix=False,allow_checkpoint=False):
    projected = tree.get("projected_forces") is True
    run.require(not allow_checkpoint or (projected and not allow_prefix),
                "only projected checkpoints may have uncertified frontier cells")
    if "root_domain" in tree:
        run.require(not allow_prefix and mode=="colored" and tree["rounds"]==0
                    and set(tree)-{"threshold"}=={"root_domain","rounds","seven_floors","nodes"},"invalid inherited physical tree")
        raw=run.sdp.initial_box(instance,mask)
        box,_,_,_=run.sextic_domain(instance,mask,raw,tree["root_domain"],replay=True)
        rows=tree["nodes"]
        if "threshold" in tree:
            threshold=F(tree["threshold"])
            run.require(box is not None and threshold<instance.U,"unrelated physical root floor")
            values=[]
            run.candidate_sublevel_partition(run.read_json(run.SETUP),box,tree["seven_floors"],rows,
                        audit=audit,physical=mask,initial_dual=tree["root_domain"].get("ordered_force_root",False),
                        root_value=values)
            run.require(len(values)==1 and values[0]>threshold,"unproved physical graph floor")
            return {"nodes":1,"leaves":1,"open_leaves":0,"threshold":str(threshold),
                    "sublevel_dual_floor":str(values[0]),"violations":0}
        if box is None:
            run.require(not rows,"nodes below an empty graph root")
        else:
            run.require(run.candidate_sublevel_partition(run.read_json(run.SETUP),box,tree["seven_floors"],rows,
                        audit=audit,physical=mask,initial_dual=tree["root_domain"].get("ordered_force_root",False),
                        moment_check=partial(replay_sextic_cell,run)),"incomplete physical energy partition")
        return {"nodes":len(rows),"leaves":sum("split" not in r for r in rows.values()) if rows else 1,
                "open_leaves":0,"threshold":str(instance.U),"violations":0}
    closed_roots=tree.get("closed_roots")
    if allow_prefix:
        run.require(isinstance(closed_roots,list) and closed_roots and all(type(i) is int and i>=0 for i in closed_roots)
                    and closed_roots==sorted(set(closed_roots)),"invalid partition prefix roots")
        tree={k:v for k,v in tree.items() if k!="closed_roots"}
    if projected:
        run.require(mode=="colored" and tree["rounds"]==0 and tree["seven_floors"]=={} and
                    set(tree)-{"threshold"}=={"rounds","seven_floors","nodes","projected_forces"},
                    "unexpected projected partition premise")
        tree = {k:v for k,v in tree.items() if k!="projected_forces"}
    run.require(set(tree)-{"root_cuts","threshold","conditional","domain_ceiling","ordered_force_root"}=={"rounds","seven_floors","nodes"} and type(tree["rounds"]) is int
                and tree["rounds"]>=0,"invalid partition premises")
    threshold=F(tree.get("threshold",instance.U))
    run.require(threshold<=instance.U and ("domain_ceiling" not in tree or tree.get("conditional") is True),
                "unrelated partition threshold")
    box,slacks,cuts=run.partition_premises(instance,mask,tree["rounds"],bounds,audit=audit)
    external=None
    if "ordered_force_root" in tree:
        run.require(mode=="colored" and tree["ordered_force_root"] is True
                    and all("orbit_maximum" not in r and "parent_support" not in r for r in tree["nodes"].values()),
                    "unexpected change of labeling inside ordered partition")
        root,external=run.ordered_force_budget(instance,mask,True)
        run.require(root is not None,"partition starts on empty ordered support")
        box=tuple((max(a,l),min(b,h)) for (a,b),(l,h) in zip(root,box,strict=True))
    instance,box=run.partition_threshold(instance,box,tree,mode)
    if "root_cuts" in tree:
        run.require(mode=="force" and tree["rounds"]==0 and set(tree["root_cuts"])-
                    {"area","force_squares","local_gram","seven_floors","moment_support"}=={"rank","pair","lift"},
                    "unexpected partition root cuts")
    cuts=dict(tree.get("root_cuts",cuts),area=True,seven_floors=tree["seven_floors"])
    nodes=tree["nodes"]
    ordered_cells=any("ordered_force_cell" in row or "parent_support" in row for row in nodes.values())
    root_order=run.sdp.order_chain(run.N,mask) if mode=="force" else ()
    pending=[(0,box,root_order)]
    seen=set()
    missing=set()
    leaves=0
    prefix_bounds={}
    while pending:
        i,box,cell_order=pending.pop()
        key=str(i)
        if (allow_prefix or allow_checkpoint) and key not in nodes:
            missing.add(i)
            continue
        run.require(key in nodes and key not in seen,"missing or repeated partition node")
        seen.add(key)
        row=nodes[key]
        if projected:
            run.require(set(row) in ({"moment"},{"moment","split","orbit_maximum"}),
                        "unknown projected node")
            costs = {}
            cell = (box,*cell_order) if i else None
            graph,support,floor = run.check_projected_moment(instance,mask,bounds,row["moment"],
                    cell=cell,costs=costs,audit=audit)
            if "split" in row:
                run.require(floor is not None and floor<=threshold,"split below a closed projected node")
                children = run.projected_children(graph,support,floor,costs,row)
                pending.extend((2*i+1+j,child,state) for j,(child,*state) in enumerate(children))
            else:
                run.require(floor is None or floor>threshold,"inconclusive projected leaf")
                leaves+=1
                if allow_prefix:
                    prefix_bounds[key]=str(instance.U if floor is None else floor)
        elif set(row)-{"parent_support"} in ({"split"},{"split","orbit_maximum"}):
            if "parent_support" in row:
                run.require(mask!=0 and threshold==instance.U,"unrelated physical cell contraction")
                box=replay_shell_parent_support(run,instance,mask,box,cell_order,row["parent_support"],mask,audit)
                cell_order=root_order
            children=run.partition_children(mask,box,row,mode,tree["rounds"])
            orders=run.child_maximum_orders(mask,box,row,cell_order) if ordered_cells else ((),())
            pending.extend(zip((2*i+1,2*i+2),children,orders,strict=True))
        elif set(row)=={"exhausted_graph_cover"}:
            run.require(mask!=0 and threshold==run.UPPER and
                        run.graph_cover_support(instance,mask,box,row["exhausted_graph_cover"],True) is None,
                        "a surviving native cover cell intersects the partition")
            if allow_prefix:
                prefix_bounds[key]=str(instance.U)
            leaves+=1
        elif set(row)=={"chain_budget"}:
            j=row["chain_budget"]
            run.require(mode=="force" and type(j) is int and 0<=j<len(slacks)
                        and run.restricted_chain_floor(box,slacks[j])>threshold,"inconclusive physical cell budget")
            leaves+=1
        elif set(row) in ({"force_cell"},{"ordered_force_cell"}):
            run.require(mask!=0 and threshold==instance.U,"unrelated force continuation")
            field=next(iter(row))
            floor=replay_shell_force(run,instance,mask,box,row[field],audit,mask,
                                     cell_order if field=="ordered_force_cell" else ())
            if allow_prefix:
                prefix_bounds[key]=str(floor)
            leaves+=1
        elif set(row)=={"rank_envelope"}:
            # Colored partition rank_envelope certificates use labeled domains;
            # shell_tree_cases (unlabeled) is replayed separately at replay_shell_prefix.
            run.require(mode=="colored","rank envelope outside the colored partition")
            run.labeled_rank_floor(instance,mask,box,mask,row["rank_envelope"])
            if allow_prefix:
                prefix_bounds[key]=str(instance.U)
            leaves+=1
        elif "sextic_domain" in row:
            run.require(mode=="colored","sextic receipt outside the colored partition")
            floor=replay_sextic_cell(run,instance,mask,box,row,external)
            run.require(floor is None or floor>threshold,"inconclusive sextic cell")
            if allow_prefix:
                prefix_bounds[key]=str(instance.U if floor is None else min(instance.U,floor))
            leaves+=1
        elif mode=="colored":
            run.require(set(row)=={"moment"},"invalid moment leaf")
            proof=row["moment"]
            tag=proof["mask"]
            outer,parts=run.mixed_orbit_domain(instance,tag,mask,box)
            floor=run.colored_floor(instance,tag,outer,proof,mixture_mask=mask,cell_box=box)
            run.require(floor>threshold,"moment partition leaf below exclusion threshold")
            if allow_prefix:
                prefix_bounds[key]=str(floor)
            colored_orbit_audit(run,instance,tag,outer,angular=True)
            for orbit,mix in zip(run.edge_orbits(tag),parts,strict=True):
                run.require(sum(m for m,_,_ in mix)==len(orbit),"wrong orbit mass on cell")
                audit_marginal_intervals(run,outer[orbit[0]],mix)
            leaves+=1
        else:
            profile_source=None
            if "profile" in row:
                name,params=profile_source=row["profile"]
                run.require(params is None or isinstance(params,list),"invalid marginal coefficients")
                native_sublevel=row.get("native_sublevel",False)
                run.require(type(native_sublevel) is bool and (not native_sublevel or
                            tree.get("conditional") is True and threshold<run.UPPER),"unrelated native energy sublevel")
                pivots=row.get("native_pivots")
                run.require("native_pivots" not in row or (native_sublevel and params is not None and
                            isinstance(pivots,list) and pivots),"unexpected native SOS projection")
                model,used=run.partition_profile_model(instance,mask,box,bounds,slacks,cuts,name,params,
                                                       check=True,native_sublevel=native_sublevel,native_pivots=pivots)
                run.require((used is None)==(params is None),"profile projection missing")
                row={k:v for k,v in row.items() if k not in ("profile","native_sublevel","native_pivots")}
            else:
                model=run.partition_force_model(instance,mask,box,bounds,slacks,cuts,check=True)
            if model is None:
                run.require(row=={"empty":True},"unexpected witness on empty cell")
            else:
                run.require(set(row)-{"shell_rank","conditional_gamma","cell_pairs","profile_tangent","fragment_costs","fragment_profiles","tetra_frames"} in ({"dual"},{"dual","curve_coefficients"}),"invalid force leaf")
                if "cell_pairs" in row:
                    model=run.base.with_pair_moment_rows(model,row["cell_pairs"])
                if "fragment_costs" in row:
                    run.require(row["fragment_costs"] is True,"invalid conditional fragment receipt")
                    model=run.with_fragment_costs(model,profiles=row.get("fragment_profiles",False))
                run.require("fragment_profiles" not in row or ("fragment_costs" in row and
                            (row["fragment_profiles"] is True or row["fragment_profiles"]=="quadratic_chord")),
                            "missing fragment profile premise")
                if "tetra_frames" in row:
                    model=run.with_tetra_frames(model,row["tetra_frames"])
                if "profile_tangent" in row:
                    run.require(profile_source is not None,"missing partition tangent source")
                    model=run.with_cell_tangent(model,*profile_source,row["profile_tangent"])
                if "shell_rank" in row:
                    model=run.replace(model,inequalities=(*model.inequalities,
                                      *(run.shell_sdp_row(model,*cut) for cut in row["shell_rank"])))
                if "conditional_gamma" in row:
                    model=run.replace(model,inequalities=(*model.inequalities,
                                      *(run.conditional_gamma_row(model,*cut) for cut in row["conditional_gamma"])))
                proof=row["dual"]
                floor=run.sdp.replay_certificate(model,proof)
                if "curve_coefficients" in row:
                    floor,_=run.curve_dual(model,proof,row["curve_coefficients"],replay=True)
                run.require((floor>0 if proof["farkas"] else floor>threshold),"failed force partition")
                audit(model)
            leaves+=1
    run.require(seen==set(nodes) and (leaves>0 or allow_checkpoint and seen),"unreachable partition records")
    if allow_checkpoint:
        return {"nodes":len(seen),"leaves":leaves,"open_leaves":len(missing),
                "prefix_frontier":sorted(missing),"threshold":str(threshold),"violations":0}
    if allow_prefix:
        ancestors=set()
        for i in missing:
            while i:
                i=(i-1)//2
                ancestors.add(i)
        run.require(all(str(i) in seen and i not in ancestors for i in closed_roots),"unproved partition subtree")
        return {"nodes":len(seen),"leaves":leaves,"open_leaves":len(missing),"closed_roots":closed_roots,
                "prefix_frontier":sorted(missing),"colored_leaf_floors":prefix_bounds,"threshold":str(threshold),"violations":0}
    return {"nodes":len(seen),"leaves":leaves,"open_leaves":0,"threshold":str(threshold),"violations":0}


def replay_candidate_subcells(run,instance,setup,path,audit):
    record=run.read_json(path)
    rows=record["rows"]
    parent=record["parent"]
    run.require(set(record)=={"parent","ordered_rounds","seven_floors","rows"} and type(parent) is int and parent>=0
                and path.name==f"{parent}.{len(rows)}.json.gz","unrelated candidate subcells")
    parents={}
    seen=set()
    for piece in (run.PREFIX,*run.localization_extensions()):
        items=run.read_json(piece)
        if piece==run.PREFIX:
            items=items["nodes"]
        run.require(not seen.intersection(items),"replaced candidate node")
        seen.update(items)
        for key,item in items.items():
            node=run.CertNode.from_json(item["node"])
            if node.kind=="split":
                for side,i in enumerate(node.children):
                    run.require(i not in parents and i>node.node_id==int(key),"invalid candidate parent")
                    parents[i]=node,side
        del items
    chain=[]
    i=parent
    while i:
        node,side=parents[i]
        chain.append((node,side))
        i=node.node_id
    root,ref,_,_=run.candidate_reference()
    run.require(root.instance==instance and root.weak_mask==setup["candidate"],"different candidate instance")
    cell=root.box
    for node,side in reversed(chain):
        cell=run.loc._child_boxes(run.loc._clip_order(cell,root.order),node.split_edge,node.split_value)[side]
    obj=run.sdp.energy_model(run.candidate_model(root,run.loc._clip_order(cell,root.order)),ref.distances)
    obj=run.restrict_candidate_objective("energy",obj,record["ordered_rounds"])
    missing=[]
    run.candidate_sublevel_partition(setup,obj[0].box,record["seven_floors"],rows,audit=audit,prefix=missing,moment_check=partial(replay_sextic_cell,run))
    closed=sum("split" not in v for v in rows.values())
    run.require(closed>0 and missing,"redundant or empty candidate prefix")
    return {"parent":parent,"nodes":len(rows),"closed_subcells":closed,"open_subcells":sorted(missing)}


def replay_partition_prefix(run,instance,required,path,audit):
    label,mode,tag=path.name.removesuffix(".json.gz").split(".")
    mask=int(label)
    tree=run.read_json(path)
    run.require(label==str(mask) and mask in required and mode in ("force","colored") and
                tag==f"{min(tree['closed_roots'])}_{len(tree['nodes'])}","unrelated partition prefix")
    return replay_partition(run,instance,mask,mode,run.table_bounds(),tree,audit,allow_prefix=True)


def replay_shell_force(run,instance,mask,box,proof,audit,physical,inherited_order=()):
    if "fixed_partition" in proof:
        run.require(set(proof)=={"fixed_partition","seven_floors"} and proof["fixed_partition"],
                    "invalid fixed shell tree")
        run.require(run.candidate_sublevel_partition(run.read_json(run.SETUP),box,proof["seven_floors"],
                    proof["fixed_partition"],audit=audit,physical=physical,shell_case=(mask,inherited_order),
                    moment_check=partial(replay_sextic_cell,run)),"incomplete fixed shell tree")
        return instance.U
    model=run.shell_force_model(instance,mask,box,physical,inherited_order)
    floor=instance.U
    if model is None:
        run.require(proof=={"empty":True},"nonempty certificate on an empty shell domain")
    elif "sextic_premise" in proof:
        premise=proof["sextic_premise"]
        run.require(set(proof)<={"sextic_premise","sparse_leaf"} and
                    (physical or "profile" not in premise["cuts"] or premise["cuts"]["profile"][0]==f"shell_histogram_{mask}"),
                    "unrelated shell force profile")
        model=run.candidate_cut_model(model,premise["cuts"])
        if audit is not None:
            audit(run.replace(model,order=run.shell_cell_order(mask,box,inherited_order)))
        domain,profile=run.force_moment_domain(model,premise,True)
        if domain is None:
            run.require("sparse_leaf" not in proof,"unused shell sextic certificate")
        else:
            bound=replay_sextic_cell(run,instance,physical,domain,proof["sparse_leaf"],profile)
            run.require(bound is None or bound>instance.U,"open shell force-moment leaf")
    else:
        run.require(set(proof) in ({"cuts","dual"},{"cuts","dual","curve_coefficients"})
                    and (physical or "profile" not in proof["cuts"] or proof["cuts"]["profile"][0]==f"shell_histogram_{mask}"),
                    "unknown shell force proof")
        model=run.candidate_cut_model(model,proof["cuts"])
        if audit is not None:
            # The emitted order_RLT rows use the stabilizer of this shell
            # cell. The corner audit needs that same ordered domain.
            audit(run.replace(model,order=run.shell_cell_order(mask,box,inherited_order)))
        dual=proof["dual"]
        bound=run.sdp.replay_certificate(model,dual)
        if "curve_coefficients" in proof:
            bound,_=run.curve_dual(model,dual,proof["curve_coefficients"],replay=True)
        run.require(bound>(0 if dual["farkas"] else instance.U),"unclosed shell force root")
        if not dual["farkas"]:
            floor=bound
    return floor


def replay_shell_parent_support(run,instance,mask,cell,order,rec,physical,audit):
    model=run.shell_force_model(instance,mask,cell,physical,order)
    run.require(model is not None and set(rec) in ({"box"},{"box","curve"},{"box","curve","geometric"}),"invalid shell parent support")
    support=model.box
    if "curve" in rec:
        curve=rec["curve"]
        run.require(set(curve)=={"cuts","dual","curve_coefficients"} and
                    (physical or "profile" not in curve["cuts"] or
                     curve["cuts"]["profile"][0]==f"shell_histogram_{mask}"),"unrelated shell parent dual")
        model=run.candidate_cut_model(model,curve["cuts"])
        if "geometric" in rec:
            run.require(rec["geometric"] is True,"invalid shell geometric contraction")
            support,_=run.force_moment_domain(model,curve,True)
        else:
            support=run.curve_support(model,curve["dual"],curve["curve_coefficients"],replay=True)
    if audit is not None:
        audit(run.replace(model,order=run.shell_cell_order(mask,cell,order)))
    run.require(support is not None and rec["box"]==[list(map(str,b)) for b in support],
                "shell parent support differs from its contraction")
    return support


def replay_shell_tree(run,instance,mask,box,path,audit,*,prefix=False):
    tree=run.read_json(path)
    pending=[(box,tree,(),0)]
    missing=[]
    nodes=0
    leaves=0
    minimum=None
    while pending:
        cell,row,order,index=pending.pop()
        if prefix and set(row)=={"open"}:
            run.require(row["open"] is True,"invalid open shell marker")
            missing.append(index)
            continue
        nodes+=1
        force=set(row) in ({"force_cell"},{"force_root"},{"ordered_force_cell"})
        if force:
            run.require(path.name.startswith(("count_","graph_")) and ("force_root" not in row or row is tree),
                        "force certificate outside its shell topology")
            lower=replay_shell_force(run,instance,mask,cell,next(iter(row.values())),audit,
                                     mask if path.name.startswith("graph_") else 0,
                                     order if "ordered_force_cell" in row else ())
        elif set(row)=={"rank_envelope"}:
            physical=mask if path.name.startswith("graph_") else 0
            support,order,fragments=run.radial_envelope_domain(instance,mask,cell,physical)
            proof=row["rank_envelope"]
            if support is None:
                run.require(proof=={"empty":True},"unexpected radial certificate on an empty domain")
                force=True
                lower=instance.U
            else:
                run.require(set(proof)=={"dual"},"missing radial envelope dual")
                lower=run.radial_envelope_floor(support,order,fragments,proof["dual"],(instance,mask,physical))
        elif "sextic_domain" in row:
            physical=mask if path.name.startswith("graph_") else 0
            lower=replay_sextic_cell(run,instance,physical,cell,row)
            run.require(lower is None or lower>instance.U,"inconclusive sextic shell exclusion")
            # Geometry and localizing squares use E <= U. A dual margin on
            # that domain certifies exclusion, with U as the unconditional floor.
            lower=instance.U
            force=True
        elif set(row)=={"colored_cell"}:
            proof=row["colored_cell"]
            physical=mask if path.name.startswith("graph_") else 0
            tag=proof["mask"]
            outer,parts=run.mixed_orbit_domain(instance,tag,physical,cell)
            lower=run.colored_floor(instance,tag,outer,proof,mixture_mask=physical,cell_box=cell)
            colored_orbit_audit(run,instance,tag,outer,angular=True)
            for orbit,mix in zip(run.edge_orbits(tag),parts,strict=True):
                run.require(sum(n for n,_,_ in mix)==len(orbit),"wrong colored shell mass")
                audit_marginal_intervals(run,outer[orbit[0]],mix)
        elif set(row)=={"rank"}:
            lower=run.shell_rank_floor(cell,row["rank"])
        elif set(row)=={"bundle"}:
            lower=run.shell_bundle_floor(cell,row["bundle"])
        else:
            run.require(set(row)-{"parent_support"}=={"split","children"},"unknown shell tree node")
            if "parent_support" in row:
                physical=mask if path.name.startswith("graph_") else 0
                cell=replay_shell_parent_support(run,instance,mask,cell,order,row["parent_support"],physical,audit)
                order=()
            split={"split":row["split"],"orbit_maximum":True}
            children=run.partition_children(mask,cell,split,"colored",0)
            orders=run.child_maximum_orders(mask,cell,split,order)
            pending.extend(zip(children,row["children"],orders,(2*index+1,2*index+2),strict=True))
            continue
        run.require(lower>instance.U or (force and lower==instance.U),"open shell tree leaf")
        minimum=lower if minimum is None else min(minimum,lower)
        leaves+=1
    if prefix:
        run.require(missing and leaves and path.name.endswith(f".{nodes}.json.gz"),"invalid partial shell tree size")
        return {"nodes":nodes,"leaves":leaves,"open_leaves":len(missing),"open_subcells":sorted(missing),
                "minimum_terminal_floor":str(minimum)}
    return {"leaves":leaves,"open_leaves":0,"minimum_excluded_floor":str(minimum)}


def replay_shell_prefix(run,instance,path,audit):
    tag,size=path.name.removesuffix(".json.gz").split(".")
    kind,count,mask=tag.split("_")
    count,mask=int(count),int(mask)
    run.require(kind=="count" and 1<=count<=9 and mask.bit_count()==count and
                mask in dict(run.census.burnside_census(run.N,count)) and
                path.name==f"count_{count}_{mask}.{int(size)}.json.gz","unrelated shell prefix")
    return replay_shell_tree(run,instance,mask,run.shell_box(instance,mask),path,audit,prefix=True)


def replay(seal, partial_allowed,incremental=False):
    started = monotonic()
    if not (sys.flags.no_site and sys.dont_write_bytecode):
        raise RuntimeError("replay child must start with -B -S")
    sys.meta_path.insert(0, NoClarabel())
    math.exp = forbid_exp
    soft, hard = getrlimit(RLIMIT_AS)
    limit = 11 << 29
    setrlimit(RLIMIT_AS, (limit if soft < 0 else min(limit, soft), hard))

    import run_morse8_rho3 as run
    if not partial_allowed:
        with run.cached_morse_values():
            return replay_archives(run,seal,False,started)
    # Freeze every archive before reading a single premise. Concurrent
    # constructors publish complete files by rename, so hard links keep
    # each selected version fixed for proof reconstruction and the manifest.
    original = run.ARCHIVES
    with TemporaryDirectory(dir=RESULTS) as directory, ExitStack() as changes:
        changes.enter_context(run.cached_morse_values())
        snapshot = Path(directory)/"archives"
        snapshot.mkdir()
        for source in sorted(original.rglob("*.json.gz")):
            run.require(source.is_file() and not source.is_symlink() and
                        source.resolve().is_relative_to(original),"invalid archive entry")
            dest = snapshot/source.relative_to(original)
            dest.parent.mkdir(parents=True,exist_ok=True)
            os.link(source,dest)
        for name,value in list(vars(run).items()):
            if isinstance(value,Path) and value.is_relative_to(original):
                changes.enter_context(patch.object(run,name,snapshot/value.relative_to(original)))
        if incremental:
            return replay_additions(run,started)
        return replay_archives(run,False,True,started)


def replay_additions(run,started):
    """Extend the committed full replay by immutable shell, partition and localization records."""
    from Conjectures.MorseAnd2DLJ.m8_engine.core import master_verify as master
    from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import assert_no_clarabel
    revision="ded4eb227d909a4058c4071dbb33a9c550e648ed"
    def committed(path):
        return json.loads(subprocess.check_output(["git","show",f"{revision}:./{path.name}"],cwd=RESULTS))
    baseline=committed(MANIFEST)["archives"]
    report=committed(PROGRESS)
    # The frozen Wave 3 replay extended the Wave 2 inventory.
    run.require(report["baseline_commit"]=="16c4404aac4118a536d80f2fe74c4b2fcc23af24"
                and report["baseline_archives_preserved"]+report["freshly_replayed_archives"]==len(baseline)
                and not report["clarabel_imported"] and not report["dsdp_imported"]
                and report["math_exp_calls"]==0,"unverified incremental predecessor")
    prior_candidate_nodes=report["localization"]["nodes"]
    run.require(not REPORT.exists(),"a sealed inventory requires full replay")
    run.require(report["total_failures"]==0 and report["status"]=="partial"
                and report["sha256_manifest_count"]==len(baseline),"unverified baseline")
    inventory=master.write_manifest(run.ARCHIVES,run.ARCHIVES.parent/MANIFEST.name)
    hashes=inventory["archives"]
    run.require(all(hashes.get(k)==v for k,v in baseline.items()),"verified baseline archives changed")
    additions=sorted(set(hashes)-set(baseline))
    floors,base_counts=base_bounds(run,master)
    run.require(report["prior_bounds"]=={str(k):str(v) for k,v in floors.items()} and
                report["sha256_verified_base_archives"]==base_counts,"induction premises differ")
    setup=run.read_json(run.SETUP)
    instance,masks,census=replay_setup(run,setup)
    run.require(all(report[k]==v for k,v in census.items()) and report["candidate_mask"]==setup["candidate"],
                "census differs from verified baseline")
    required=set(masks)-{setup["candidate"]}
    missing=set(report["open_non_candidate"])
    graph_bounds={int(g):F(v) for g,v in report["sublevel_graph_lower_bounds"].items()}
    # Copying the result of a baseline replay only applies to a digest-matched file.
    callbacks={k:lambda path,audit:{"reused":True} for k in baseline}
    candidate_parts=[]
    shell_masks={}
    shell_additions={}
    affected_counts=set()
    for name in additions:
        path=run.ARCHIVES/name
        if path==run.CANDIDATE:
            callbacks[name]=partial(replay_localization,run,instance,setup,run.read_json(run.RIGIDITY))
        elif path in run.localization_extensions():
            candidate_parts.append(name)
            callbacks[name]=lambda p,audit:{"added_nodes":len(run.read_json(p))}
        elif path.parent.name=="fragment_covers":
            callbacks[name]=partial(replay_fragment_cover,run,instance)
        elif path.parent.name=="shell_trees":
            kind,index,mask=path.name.removesuffix(".json.gz").split("_")
            index,mask=int(index),int(mask)
            run.require(path.name==f"{kind}_{index}_{mask}.json.gz","invalid shell tree name")
            if kind=="count":
                run.require(1<=index<=9,"invalid shell count")
                if index not in shell_masks:
                    domain={g for g,_ in run.census.burnside_census(run.N,index) if g.bit_count()==index}
                    direct=f"shell_rank/count_{index}.json.gz"
                    covered=set(map(int,run.read_json(run.ARCHIVES/direct))) if direct in baseline else set()
                    covered.update(int(k.removesuffix(".json.gz").rsplit("_",1)[1]) for k in baseline
                                   if k.startswith(f"shell_trees/count_{index}_"))
                    prior=report["shell_topologies"][str(index)]
                    run.require(covered<=domain and prior=={"excluded":len(covered),"total":len(domain)},
                                "baseline shell domain differs")
                    shell_masks[index]=domain,covered
                domain,covered=shell_masks[index]
                run.require(mask in domain-covered,"repeated or unrelated shell topology")
                covered.add(mask)
                affected_counts.add(index)
                box=run.shell_box(instance,mask)
            else:
                run.require(kind=="graph" and mask==index and mask in required and mask!=0,
                            "invalid physical shell domain")
                box=run.sdp.initial_box(instance,mask)
                shell_additions[mask]="shell_geometry"
            callbacks[name]=partial(replay_shell_tree,run,instance,mask,box)
        elif path.parent.name=="shell_prefixes":
            callbacks[name]=partial(replay_shell_prefix,run,instance)
        elif path.parent.name=="candidate_subcells":
            callbacks[name]=partial(replay_candidate_subcells,run,instance,setup)
        elif path.parent.name=="partition_prefixes":
            callbacks[name]=partial(replay_partition_prefix,run,instance,required)
        elif path.parent==run.ARCHIVES and (name.endswith(".force_floor.json.gz") or
                (name.endswith(".symmetric.json.gz") and "squares" not in run.read_json(path))):
            mask=int(name.split(".",1)[0])
            closed=name.endswith(".symmetric.json.gz")
            suffix="symmetric" if closed else "force_floor"
            run.require(mask in required and name==f"{mask}.{suffix}.json.gz","unrelated projected root")
            callbacks[name]=lambda p,audit,g=mask,c=closed:replay_projected_root(
                run,instance,g,run.table_bounds(),run.read_json(p),audit,exclusion=c)
            if closed:
                shell_additions[mask]="symmetric_moments"
            elif mask in missing:
                graph_bounds[mask]=max(graph_bounds[mask],F(run.read_json(path)["floor"]))
        elif path.parent.name in ("partition_floors","partitions"):
            label,mode,*_=path.name.split(".")
            mask=int(label)
            tree=run.read_json(path)
            threshold=F(tree.get("threshold",instance.U))
            run.require(mask in required and label==str(mask) and mode in ("force","colored")
                        and (path.parent.name=="partitions")== (threshold==instance.U),"invalid partition domain")
            callbacks[name]=lambda p,audit,g=mask,m=mode:replay_partition(
                run,instance,g,m,run.table_bounds(),run.read_json(p),audit)
            if mask in missing:
                graph_bounds[mask]=max(graph_bounds[mask],threshold)
            if threshold==instance.U:
                shell_additions[mask]=mode+"_tree"
        else:
            raise ValueError(f"{name} requires a full --partial replay")
    if candidate_parts:
        def localization(path,audit):
            # Trusted receipts only supply their topology and closure counters.
            # Release their dense duals before reconstructing new child models.
            def retain_closures(rows):
                for record in rows.values():
                    if "receipt" in record:
                        receipt=record["receipt"]
                        record["receipt"]={k:receipt[k] for k in ("closure","representative")}
            archive=run.read_json(path)
            retain_closures(archive["nodes"])
            trusted=set(map(int,archive["nodes"]))
            for piece in run.localization_extensions():
                rows=run.read_json(piece)
                run.require(not rows.keys() & archive["nodes"].keys(),"candidate node replacement")
                if piece.name in baseline:
                    retain_closures(rows)
                    trusted.update(map(int,rows))
                    archive["nodes"].update(rows)
                else:
                    # Hold one new subtree's duals at a time during replay.
                    archive["nodes"].update(dict.fromkeys(rows,piece))
                del rows
            run.require(len(trusted)==report["localization"]["nodes"],"baseline candidate count differs")
            return replay_localization_prefix(run,instance,setup,run.read_json(run.RIGIDITY),
                                              archive=archive,audit=audit,verified_ids=trusted)
        callbacks[run.PREFIX.name]=localization
    def measured(name,fn):
        def check(path,audit):
            result=fn(path,audit)
            print(f"replayed {name} elapsed={monotonic()-started:.1f}s",file=sys.stderr,flush=True)
            return result
        return check
    for name in [*additions,*([run.PREFIX.name] if candidate_parts else [])]:
        callbacks[name]=measured(name,callbacks[name])
    audit=master.verify_all(run.ARCHIVES,run.ARCHIVES.parent/MANIFEST.name,callbacks,[(run.POTENTIAL,run.D)])
    if candidate_parts:
        report["localization"].update(audit["replays"][run.PREFIX.name])
    if run.CANDIDATE.name in additions:
        complete_location=audit["replays"][run.CANDIDATE.name]
        run.require(report["localization"]["nodes"]==complete_location["nodes"] and
                    report["localization"]["open_leaves"]==0,"full tree differs from its journal")
        report["localization"].update(complete_location)
        candidate=setup["candidate"]
        graph_bounds[candidate]=max(graph_bounds[candidate],min(instance.U,F(complete_location["energy"][0])))
    for k in affected_counts:
        domain,covered=shell_masks[k]
        report["shell_topologies"][str(k)]={"excluded":len(covered),"total":len(domain)}
        if covered==domain:
            # Baseline trees already proved strict exclusion. Reconstruct their
            # numerical margins only when a formerly open count becomes complete.
            direct=f"shell_rank/count_{k}.json.gz"
            values=[F(report["shell_rank"][direct]["minimum_excluded_floor"])] if direct in baseline else []
            for name in hashes:
                if name.startswith(f"shell_trees/count_{k}_"):
                    stats=audit["replays"][name]
                    if name in baseline:
                        stats=report.get("new_archive_replays",{}).get(name)
                        if stats is None:
                            mask=int(name.removesuffix(".json.gz").rsplit("_",1)[1])
                            stats=replay_shell_tree(run,instance,mask,run.shell_box(instance,mask),run.ARCHIVES/name,None)
                    values.append(F(stats["minimum_excluded_floor"]))
            entry=report["all_strong_shell_coverage"][k]
            entry.update(floor=str(max(F(entry["floor"]),min(values))),excluded=True)
    if affected_counts and 0 in missing:
        cover=report["all_strong_shell_coverage"]
        graph_bounds[0]=max(graph_bounds[0],min(F(row["floor"]) for row in cover))
        if all(row["excluded"] for row in cover):
            shell_additions[0]="shell_geometry"
    for graph,stage in shell_additions.items():
        if graph in missing:
            missing.remove(graph)
            del graph_bounds[graph]
            report["noncandidate_stages"][stage]+=1
    for name in additions:
        if name.startswith(("partitions/","partition_floors/")):
            report["partition_trees"][name]=audit["replays"][name]
        elif name.endswith((".force_floor.json.gz",".symmetric.json.gz")):
            report["invariant_moments"][name]=audit["replays"][name]
    assert_no_clarabel()
    run.require(not any(m.partition(".")[0] in ("cvxopt","dsdp") for m in sys.modules) and EXP_CALLS==0,
                "solver or floating exponential during incremental replay")
    run.require(missing or report["localization"]["open_leaves"],"complete coverage requires --seal")
    run.require(len(required)-len(missing)==sum(report["noncandidate_stages"].values()),"graph counts differ")
    combined_audit=Counter(report["archive_box_audit"])
    combined_audit.update(audit["archive_box_audit"])
    report.update(verification_mode="incremental",baseline_commit=revision,
                  baseline_archives_preserved=len(baseline),freshly_replayed_archives=len(additions),
                  reused_candidate_nodes=prior_candidate_nodes,
                  added_candidate_nodes=report["localization"]["nodes"]-prior_candidate_nodes,
                  new_archive_replays={k:audit["replays"][k] for k in additions},
                  sha256_manifest_count=len(hashes),open_non_candidate=sorted(missing),
                  noncandidate_excluded=len(required)-len(missing),total_failures=audit["total_failures"],
                  clarabel_imported=audit["clarabel_imported"],dsdp_imported=False,math_exp_calls=EXP_CALLS,
                  L_8_proved=str(run.base.round_down(min(graph_bounds.values()))),
                  unrounded_lower_bound=str(min(graph_bounds.values())),
                  sublevel_graph_lower_bounds={str(g):str(v) for g,v in graph_bounds.items()},
                  incremental_box_audit=audit["archive_box_audit"],
                  archive_box_audit=dict(combined_audit),
                  row_soundness=audit["row_soundness"],separation_identities=audit["separation_identities"],
                  threads=audit["threads"],
                  replay_wall_seconds=monotonic()-started,peak_rss_kib=getrusage(RUSAGE_SELF).ru_maxrss)
    run.require(master._digests(master._archives(RESULTS/"archives"))==hashes,"live archive inventory changed")
    write_report(PROGRESS_MANIFEST,inventory)
    write_report(MANIFEST,inventory)
    write_report(PROGRESS,report)
    print(json.dumps({k:report[k] for k in ("sha256_manifest_count","freshly_replayed_archives",
          "noncandidate_excluded","total_failures","L_8_proved","replay_wall_seconds","peak_rss_kib")}),flush=True)


def replay_archives(run,seal,partial_allowed,started):
    from verify_morse_base import replay_force_exclusion
    from Conjectures.MorseAnd2DLJ.m8_engine.core import master_verify as master
    from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import assert_no_clarabel

    assert_no_clarabel()
    setup = run.read_json(run.SETUP)
    instance, masks, census_details = replay_setup(run, setup)
    candidate = setup["candidate"]
    required = set(masks) - {candidate}
    exclusions = {}
    callbacks = {}
    replayed = 0

    def add(path, fn):
        name=path.relative_to(run.ARCHIVES).as_posix()
        def measured(current,audit):
            nonlocal replayed
            result=fn(current,audit)
            replayed+=1
            if replayed%25==0 or replayed==len(callbacks):
                print(f"replayed {replayed}/{len(callbacks)} archives, elapsed={monotonic()-started:.1f}s, last={name}",
                      file=sys.stderr,flush=True)
            return result
        callbacks[name] = measured

    for path in (run.ARCHIVES/"fragment_covers").glob("*.json.gz"):
        add(path,partial(replay_fragment_cover,run,instance))

    def census_replay(path, audit):
        run.require(run.read_json(path) == setup, "setup changed during replay")
        return census_details
    add(run.SETUP, census_replay)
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

    support_cut = instance.r_min
    import morse3_separation as sep
    floors,base_archive_counts = base_bounds(run, master)
    def separation(path, audit):
        row = sep.replay(run.read_json(path), floors)
        run.require((F(row["tau"]), F(row["energy_upper"]), F(row["r_min"]), F(row["diameter"])) ==
                    (instance.tau, instance.U, instance.r_min, instance.diameter), "separation differs")
        return {**{k:row[k] for k in ("r_min","diameter","radial_comparison","triangle_cover")},
                "physical_audit":sep.pressure_test(row)}
    add(run.SEPARATION, separation)

    for path in (run.ARCHIVES / "exclusion").glob("*.json.gz"):
        label, stage = path.name.removesuffix(".json.gz").split(".")
        mask = int(label)
        run.require(label == str(mask) and mask in required - claimed_deletions
                    and mask not in exclusions and stage in run.STAGES,
                    "invalid or duplicate exclusion archive")
        exclusions[mask] = stage
        callback = master.exclusion_archive_replay(instance, mask)

        def exclusion(path, audit, callback=callback, stage=stage):
            if stage == "force_branch":
                graph_mask = int(path.name.split(".", 1)[0])
                archive_root = path.parent.parent
                if run.TABLES.exists() and run.DELETIONS.exists():
                    tables_and_deletions(archive_root / run.TABLES.name, audit)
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
        add(path, exclusion)

    root_floors = {}
    root_exclusions = set()
    for path in (run.ARCHIVES / "root_bounds").glob("*.json.gz"):
        g = int(path.name.split(".",1)[0])
        run.require(path.name == f"{g}.json.gz" and g in masks, "unrelated force root")
        claim = run.read_json(path)["floor"]
        if claim is None or F(claim)>instance.U:
            run.require(g != candidate,"force bound contradicts candidate")
            root_exclusions.add(g)
        def force_bound(path,audit,g=g,closed=claim is None or F(claim)>instance.U):
            tables_and_deletions(path.parent.parent / run.TABLES.name,audit)
            row = run.read_json(path)
            run.require(type(row["residuals"]) is bool and set(row["cuts"])-{"area","force_squares","local_gram","seven_floors","moment_support"} == {"rank","pair","lift"},
                        "invalid force support")
            model = run.force_root_model(instance,g,bounds,row["cuts"],row["residuals"])
            if model is None:
                run.require(row["proof"] is None,"unexpected force root dual")
                floor = None
            else:
                value = run.sdp.replay_certificate(model,row["proof"])
                floor = None if row["proof"]["farkas"] else run.base.round_down(value)
                if "curve_coefficients" in row:
                    run.require(floor is not None,"unexpected scalar split of a Farkas certificate")
                    alternate,_=run.curve_dual(model,row["proof"],row["curve_coefficients"],replay=True)
                    floor=max(floor,run.base.round_down(alternate))
                audit(model)
            run.require(row["floor"] == (None if floor is None else str(floor))
                        and (floor is None or floor>instance.U) == closed,
                        "force root bound differs")
            if floor is not None:
                root_floors[g] = max(floor, root_floors.get(g, floor))
            return {"floor": row["floor"]}
        add(path,force_bound)

    chain_exclusions = set()
    for path in (run.ARCHIVES/"force_chains").glob("*.json.gz"):
        g = int(path.name.split(".",1)[0])
        run.require(g in required and path.name==f"{g}.json.gz", "unrelated force contraction chain")
        value = run.read_json(path)["floor"]
        if value is None or F(value)>instance.U:
            chain_exclusions.add(g)
        def force_chain(path,audit,g=g):
            tables_and_deletions(path.parent.parent/run.TABLES.name,audit)
            record = run.read_json(path)
            value, _, changed = run.replay_force_chain(instance,g,bounds,record["rows"],audit=audit)
            floor = run.base.round_down(value) if value is not None else None
            run.require(record["floor"]==(None if floor is None else str(floor)) and
                        (floor is None or floor>instance.U)==(g in chain_exclusions), "force chain floor differs")
            if floor is not None:
                root_floors[g] = max(floor,root_floors.get(g,floor))
            return {"lower":record["floor"],"contracted_edges":changed,"rounds":len(changed),
                    "scalar_chord_point_checks":12*run.EDGE_COUNT*len(changed),"violations":0}
        add(path,force_chain)

    for path in (run.ARCHIVES/"profile_roots").glob("*.json.gz"):
        mask=int(path.name.split(".")[0])
        run.require(mask in required and path.name==f"{mask}.json.gz","invalid combined profile archive")
        declared=run.read_json(path)["floor"]
        if declared is None or F(declared)>instance.U:
            root_exclusions.add(mask)
        def profile_replay(path,audit,mask=mask):
            tables_and_deletions(path.parent.parent/run.TABLES.name,audit)
            row=run.read_json(path)
            model=run.force_root_model(instance,mask,bounds,row["cuts"],True)
            model,_=run.with_native_profile(model,row["source"],row["params"],check=True)
            value=run.sdp.replay_certificate(model,row["dual"])
            if row["dual"]["farkas"]:
                run.require(value>0 and "curve_coefficients" not in row,"invalid profile contradiction")
                value=None
            elif "curve_coefficients" in row:
                value,_=run.curve_dual(model,row["dual"],row["curve_coefficients"],replay=True)
            floor=None if value is None else run.base.round_down(value)
            run.require(row["floor"]==(None if floor is None else str(floor)),"combined profile floor differs")
            if floor is not None:
                root_floors[mask]=max(floor,root_floors.get(mask,floor))
            audit(model)
            return {"lower":row["floor"],"source":row["source"],"scalar_checks":9*run.EDGE_COUNT,"violations":0}
        add(path,profile_replay)

    polished = set()
    for path in (run.ARCHIVES / "polished").glob("*.json.gz"):
        mask = int(path.name.split(".",1)[0])
        run.require(path.name == f"{mask}.json.gz" and mask in required, "unrelated polished tree")
        def replay_polished(path,audit,mask=mask):
            tables_and_deletions(path.parent.parent/run.TABLES.name,audit)
            nodes = run.read_json(path)
            stack = [(0,run.sdp.initial_box(instance,mask))]
            seen = set()
            while stack:
                i,box = stack.pop()
                key = str(i)
                run.require(key in nodes and key not in seen,"incomplete polished tree")
                seen.add(key)
                row = nodes[key]
                if "split" in row:
                    run.require(set(row)=={"split"},"invalid polished split")
                    edge,cut = row["split"]
                    children = run.loc._child_boxes(box,edge,F(cut))
                    stack.extend(zip((2*i+1,2*i+2),children,strict=True))
                    continue
                run.require(set(row)-{"curve_coefficients"}=={"cuts","residuals","proof"} and type(row["residuals"]) is bool
                            and set(row["cuts"])-{"area","force_squares","local_gram","seven_floors","moment_support"}=={"rank","pair","lift"},"invalid polished receipt")
                model = run.force_root_model(instance,mask,bounds,row["cuts"],row["residuals"],box)
                if model is None:
                    run.require(row["proof"] is None and "curve_coefficients" not in row,"unexpected proof on an empty support")
                else:
                    proof = row["proof"]
                    bound = run.sdp.replay_certificate(model,proof)
                    if "curve_coefficients" in row:
                        bound, _ = run.curve_dual(model, proof, row["curve_coefficients"], replay=True)
                    run.require(proof["farkas"] or bound>instance.U,"inadequate polished leaf")
                    audit(model)
            run.require(seen==set(nodes),"unreachable polished nodes")
            return {"nodes":len(seen),"open_leaves":0}
        polished.add(mask)
        add(path,replay_polished)

    for path in sorted((run.ARCHIVES/"candidate_subcells").glob("*.json.gz")):
        add(path,partial(replay_candidate_subcells,run,instance,setup))
    for path in sorted((run.ARCHIVES/"partition_prefixes").glob("*.json.gz")):
        add(path,partial(replay_partition_prefix,run,instance,required))
    partition_modes={}
    for path in sorted([*(run.ARCHIVES/"partitions").glob("*.json.gz"),
                        *(run.ARCHIVES/"partition_floors").glob("*.json.gz")]):
        mask_text,mode,*version=path.name.removesuffix(".json.gz").split(".")
        mask=int(mask_text)
        run.require(mask in required and str(mask)==mask_text and mode in ("colored","force"),
                    "invalid partition archive")
        def partition_replay(path,audit,mask=mask,mode=mode,version=version):
            tables_and_deletions(path.parent.parent/run.TABLES.name,audit)
            tree=run.read_json(path)
            bounded=path.parent.name=="partition_floors"
            run.require(("threshold" in tree)==bounded,"partition archive scope mismatch")
            if version:
                run.require(bounded,"versioned whole-graph partition")
                threshold=F(tree["threshold"])
                run.require(version==[f"{threshold.numerator}_{threshold.denominator}"],"partition version differs")
            result=replay_partition(run,instance,mask,mode,bounds,tree,audit)
            if bounded:
                floor=F(result["threshold"])
                root_floors[mask]=max(floor,root_floors.get(mask,floor))
            return result
        if path.parent.name=="partitions":
            partition_modes.setdefault(mask,mode)
        add(path,partition_replay)

    descent_floor = F(4,3)*floors[7]
    descent_path = run.ARCHIVES/"descent.json.gz"
    if descent_path.is_file():
        def descent_replay(path,audit):
            nonlocal descent_floor
            row = run.read_json(path)
            verified = run.deletion_descent(instance,F(row["step"]))
            run.require(verified==row,"vertex deletion gradient estimate differs")
            descent_floor=F(row["floor"])
            return row
        add(descent_path,descent_replay)
    weighted = {}
    weights_path = run.ARCHIVES / "weighted_fragments.json.gz"
    if weights_path.is_file():
        run.require(run.DELETIONS.is_file(),"weighted fragments lack proved tables")
        def weighted_replay(path, audit):
            tables_and_deletions(path.with_name(run.TABLES.name), audit)
            for raw, receipt in run.read_json(path).items():
                mask = int(raw)
                run.require(raw == str(mask) and mask in masks, "unrelated weighted fragment")
                floor = run.weighted_fragments(mask,bounds,receipt["weights"])
                run.require(F(receipt["floor"]) == floor, "fragment combination differs")
                weighted[mask] = max(weighted.get(mask,floor),floor)
            return {"floors":len(weighted)}
        add(weights_path, weighted_replay)
    fragment_moment_path=run.ARCHIVES/"seven_moment_fragments.json.gz"
    weighted_exclusions=set()
    if fragment_moment_path.is_file():
        claims=run.read_json(fragment_moment_path)["weights"]
        weighted_exclusions={int(m) for m,row in claims.items() if F(row["floor"])>instance.U}
        run.require(weighted_exclusions<=required,"fragment packing contradicts the reference")
        def replay_fragment_moments(path,audit):
            tables_and_deletions(path.with_name(run.TABLES.name),audit)
            child=run.replace(instance,n=7,is_stationary=False)
            contents=run.read_json(path)
            improved=dict(bounds)
            orbit_checks={}
            for name,row in contents["fragments"].items():
                m=int(name)
                run.require(name==str(m) and m==row["mask"] and (7,m) in bounds,"unknown fragment moment")
                box=run.sdp.initial_box(child,m)
                if "leaves" in row:
                    values,checks,_=replay_colored_cover(run,child,m,box,row["leaves"],row["mean_power"])
                    floor=min(values)
                else:
                    floor=run.colored_floor(child,m,box,row["proof"])
                    checks=0
                run.require(floor==F(row["floor"]) and floor>bounds[7,m],"inadequate fragment moment")
                improved[7,m]=floor
                orbit_checks[name]={**colored_orbit_audit(run,child,m,box),"mean_polynomial_checks":checks}
            for name,row in contents["weights"].items():
                m=int(name)
                run.require(name==str(m) and m in masks,"unexpected parent graph in packing")
                value=run.weighted_fragments(m,improved,row["weights"])
                run.require(value==F(row["floor"]) and (value>instance.U)==(m in weighted_exclusions),
                            "seven-vertex packing bound differs")
                weighted[m]=max(weighted.get(m,value),value)
            return {"fragments":len(contents["fragments"]),"packed_graphs":len(contents["weights"]),
                    "nonstationary":True,"orbit_audits":orbit_checks}
        add(fragment_moment_path,replay_fragment_moments)

    for path in (run.ARCHIVES/"angular_fragments").glob("*.json.gz"):
        code=int(path.name.split(".")[0])
        run.require(path.name==f"{code}.json.gz","invalid angular fragment name")
        def angular_fragment(path,audit,code=code):
            tables_and_deletions(path.parent.parent/run.TABLES.name,audit)
            child=run.replace(instance,n=7,is_stationary=False)
            row=run.read_json(path)
            run.require((7,code) in bounds and row["mask"]==code,"unknown angular fragment")
            box=run.sdp.initial_box(child,code)
            if "leaves" in row:
                values,_,_=replay_colored_cover(run,child,code,box,row["leaves"],row["mean_power"])
                floor=min(values)
            else:
                proof=row["proof"]
                floor=run.colored_floor(child,code,box,proof)
            run.require(floor==F(row["floor"]) and floor>bounds[7,code],"incorrect angular fragment bound")
            return {"lower":str(floor),"nonstationary":True,**colored_orbit_audit(run,child,code,box,angular=True)}
        add(path,angular_fragment)

    contraction_cache = {}
    extrema_excluded = set()
    def replay_extrema(path, audit, mask):
        if mask in contraction_cache:
            return contraction_cache[mask]
        orbits = {o[0]:o for o in run.edge_orbits(mask)}
        history = [run.sdp.initial_box(instance, mask)]
        for row in run.read_json(path):
            previous = new = history[-1]
            run.require(new is not None and row["proofs"], "invalid extremal contraction history")
            for edge, sign, receipt in row["proofs"]:
                run.require(new is not None and edge in orbits and sign in (1,-1), "invalid extremal edge")
                model = run.extremal_model(instance, mask, previous, edge, sign)
                if model is None:
                    run.require(receipt is None,"unexpected dual on empty support")
                    value = None
                else:
                    run.require(receipt is not None,"missing extremal dual")
                    value = run.sdp.replay_certificate(model,receipt,objective={model.variables["s"][edge]:sign})
                    audit(model)
                    if receipt["farkas"]:
                        value = None
                new = run.extremal_update(new,orbits[edge],sign,value)
            run.require(row["box"] == (None if new is None else [list(map(str,b)) for b in new]),
                        "extremal support mismatch")
            history.append(new)
        contraction_cache[mask] = history
        return history

    for path in run.ARCHIVES.glob("*.extrema.json.gz"):
        mask = int(path.name.split(".", 1)[0])
        run.require(path.name == f"{mask}.extrema.json.gz" and mask in masks, "unexpected extremal bound")
        claimed = run.read_json(path)
        if claimed and claimed[-1]["box"] is None:
            run.require(mask!=candidate,"extremal bound contradicts the reference")
            extrema_excluded.add(mask)
        def contraction_replay(path, audit, mask=mask):
            history = replay_extrema(path,audit,mask)
            run.require((history[-1] is None) == (mask in extrema_excluded),"extremal coverage mismatch")
            return {"rounds":len(history)-1, "empty":history[-1] is None}
        add(path,contraction_replay)

    symmetric = {}
    moment_floors = {}
    plane_path=run.ARCHIVES/"triangle_plane.json.gz"
    if plane_path.is_file():
        threshold=F(run.read_json(plane_path)["floor"])
        if threshold>instance.U:
            symmetric[131]=plane_path.name
        def plane_cover_replay(path,audit):
            tables_and_deletions(path.with_name(run.TABLES.name),audit)
            rows=run.read_json(path)
            values=[]
            checks={}
            for case,leaf in zip((3,4),rows["leaves"],strict=True):
                tag=run.triangle_plane_tag(case)
                box,_=run.mixed_orbit_domain(instance,tag,131)
                value=run.colored_floor(instance,tag,box,leaf["proof"],mixture_mask=131,plane_case=case)
                run.require(value==F(leaf["floor"]),"signed-volume cell floor differs")
                values.append(value)
                checks[str(case)]=colored_orbit_audit(run,instance,tag,box)
                checks[str(case)]["subset_average_checks"]=audit_subset_averages(run,tag)
                checks[str(case)]["marginal_force_checks"]=audit_marginal_force(run,box,leaf["proof"])
            from itertools import product
            for signs in product((-1,0,1),repeat=5):
                positive=[s for s in signs if s>=0]
                negative=[s for s in signs if s<0]
                majority,minority=sorted((positive,negative),key=len,reverse=True)
                run.require(len(majority)>=3 and all(a*b>=0 for a,b in combinations(majority,2)) and
                            (len(majority)>=4 or (len(minority)==2 and minority[0]*minority[1]>=0 and
                             all(a*b<=0 for a in majority for b in minority))),"incomplete plane sign cover")
            floor=min(values)
            run.require(floor==threshold==F(rows["floor"]),"signed-volume cover floor differs")
            moment_floors[131]=max(floor,moment_floors.get(131,floor))
            return {"cell_floors":list(map(str,values)),"sign_patterns":3**5,"orbit_audits":checks,"violations":0}
        add(plane_path,plane_cover_replay)
    for path in run.ARCHIVES.glob("*.coarse_moment.json.gz"):
        physical=int(path.name.split(".")[0])
        run.require(physical in required and path.name==f"{physical}.coarse_moment.json.gz","unexpected coarse graph")
        if F(run.read_json(path)["floor"])>instance.U:
            symmetric[physical]=path.name
        def coarse_proof(path,audit,physical=physical):
            tables_and_deletions(path.with_name(run.TABLES.name),audit)
            proof=run.read_json(path)
            tag=proof["mask"]
            outer,masses=run.mixed_orbit_domain(instance,tag,physical)
            floor=run.colored_floor(instance,tag,outer,proof,mixture_mask=physical)
            run.require(floor==F(proof["floor"]),"coarse graph energy differs")
            moment_floors[physical]=max(moment_floors.get(physical,floor),floor)
            group=run.loc._graph_actions(run.N,tag)
            transformed=0
            for orbit,parts in zip(run.edge_orbits(tag),masses,strict=True):
                weak=sum(physical>>e&1 for e in orbit)
                run.require(sum(count for count,_,_ in parts)==len(orbit) and
                            all(len(orbit)*sum(physical>>p[e]&1 for p in group)==weak*len(group)
                                for e in orbit),"wrong orbit mixture after relabeling")
                transformed+=audit_marginal_intervals(run,outer[orbit[0]],parts)
            return {"lower":str(floor),"physical_mask":physical,"averaging_mask":tag,
                    "marginal_interval_checks":transformed,"subset_average_checks":audit_subset_averages(run,tag),
                    "orbit_weak_counts":[sum(physical>>e&1 for e in o) for o in run.edge_orbits(tag)],
                    **colored_orbit_audit(run,instance,tag,outer)}
        add(path,coarse_proof)
    paths = sorted((*run.ARCHIVES.glob("*.symmetric.json.gz"), *run.ARCHIVES.glob("*.moment_floor.json.gz"),
                    *run.ARCHIVES.glob("*.force_floor.json.gz"),
                    *run.ARCHIVES.glob("*.moment_cover.json.gz"),*run.ARCHIVES.glob("*.mean_cover.json.gz"),
                    *run.ARCHIVES.glob("*.slack_floor.json.gz"),*run.ARCHIVES.glob("*.angular_floor.json.gz")))
    for path in paths:
        mask = int(path.name.split(".", 1)[0])
        exclusion = path.name.endswith(".symmetric.json.gz")
        if path.name.endswith(".force_floor.json.gz") or (exclusion and "squares" not in run.read_json(path)):
            suffix="symmetric" if exclusion else "force_floor"
            run.require(mask in required and path.name==f"{mask}.{suffix}.json.gz",
                        "unrelated projected moment archive")
            def projected_root(path,audit,mask=mask,closed=exclusion):
                if run.DELETIONS.exists():
                    tables_and_deletions(run.TABLES,audit)
                elif not bounds:
                    tables(run.TABLES,audit)
                result=replay_projected_root(run,instance,mask,bounds,run.read_json(path),audit,exclusion=closed)
                if result["lower"] is not None:
                    floor=F(result["lower"])
                    moment_floors[mask]=max(floor,moment_floors.get(mask,floor))
                return result
            add(path,projected_root)
            if exclusion:
                symmetric[mask]=path.name
            continue
        mean=path.name.endswith(".mean_cover.json.gz")
        slack=path.name.endswith(".slack_floor.json.gz")
        cover=mean or path.name.endswith(".moment_cover.json.gz")
        angular=path.name.endswith(".angular_floor.json.gz")
        suffix = "angular_floor" if angular else "slack_floor" if slack else "mean_cover" if mean else "moment_cover" if cover else "symmetric" if exclusion else "moment_floor"
        run.require((mask in required or (mask==candidate and suffix in ("moment_floor","angular_floor"))) and
                    path.name == f"{mask}.{suffix}.json.gz", "unexpected moment proof")
        if cover or slack or angular:
            exclusion=F(run.read_json(path)["floor"])>instance.U
        def moment_proof(path, audit, mask=mask, exclusion=exclusion, cover=cover,mean=mean,slack=slack):
            proof = run.read_json(path)
            run.require("maximum_edge" not in proof and "order_products" not in proof,"unexpected diameter restriction")
            support = run.sdp.initial_box(instance, mask)
            rounds = proof.get("extrema_rounds", 0)
            run.require(type(rounds) is int and rounds >= 0, "invalid contraction round")
            if rounds:
                history = replay_extrema(path.with_name(f"{mask}.extrema.json.gz"),audit,mask)
                run.require(rounds < len(history) and history[rounds] is not None,"missing extremal bound")
                support = history[rounds]
            if cover:
                leaves=proof["leaves"]
                values,checks,force_checks=replay_colored_cover(run,instance,mask,support,leaves,proof.get("mean_power",1) if mean else None)
                floor=min(values)
                coverage={"cell_floors":list(map(str,values)),"cells":len(values),"mean_polynomial_checks":checks,
                          "marginal_force_checks":force_checks,
                          "excluded_cells":sum(value>instance.U for value in values)}
            elif slack:
                inspected=[]
                floor=run.checked_cell_floor(instance,mask,support,None,proof["proof"],inspect=lambda b,d:inspected.append((b,d)))
                coverage={"marginal_force_checks":sum(audit_marginal_force(run,b,d) for b,d in inspected)}
            else:
                floor = run.colored_floor(instance, mask, support, proof)
                coverage={"marginal_force_checks":audit_marginal_force(run,support,proof)}
            run.require(floor == F(proof["floor"]) and (not exclusion or floor > instance.U),
                        "insufficient moment bound")
            run.require(mask!=candidate or floor<=instance.U,"candidate moment contradicts the stationary reference")
            moment_floors[mask] = max(moment_floors.get(mask,floor), floor)
            return {"lower": str(floor), **coverage, **colored_orbit_audit(run, instance, mask, support,
                    angular=any(b["kind"] in ("direction","plane_tensor") for b in proof.get("squares",())),
                    geometry_lifts="triangle_area" in proof.get("localizers",{}),
                    packing=any(k.startswith("spherical_average_") for k in proof.get("localizers",{})))}
        add(path, moment_proof)
        if exclusion:
            symmetric[mask] = path.name

    diameter_values={}
    small_diameter_terms=[]
    claimed_diameter={}
    intervals=run.diameter_intervals(instance)
    for path in (run.ARCHIVES/"diameter").glob("*.json.gz"):
        index=int(path.name.split(".")[0])
        run.require(0<=index<len(intervals) and path.name==f"{index}.json.gz","invalid diameter cell")
        claimed_diameter[index]=F(run.read_json(path)["floor"])
        def diameter_replay(path,audit,index=index):
            row=run.read_json(path)
            a,b=intervals[index]
            run.require(row["interval"]==list(map(str,(a,b))) and
                        row["proof"].get("maximum_edge",False) is bool(index),"invalid longest-edge premise")
            symmask=1 if index else 0
            root_lo=run.sdp.initial_box(instance,0)[0][0]
            support=((a,b),)+((root_lo,b),)*(run.EDGE_COUNT-1)
            value=run.colored_floor(instance,symmask,support,row["proof"],
                                    marginal_terms=small_diameter_terms if index==0 else None)
            run.require(value==F(row["floor"])==claimed_diameter[index],"diameter floor differs")
            diameter_values[index]=value
            return {"floor":str(value),**colored_orbit_audit(run,instance,symmask,support)}
        add(path,diameter_replay)
    diameter_excluded={0} if len(claimed_diameter)==len(intervals) and min(claimed_diameter.values())>instance.U else set()
    for path in (run.ARCHIVES/"diameter_caps").glob("*.json.gz"):
        def cap_replay(path,audit):
            data=run.read_json(path)
            cap=F(data["upper"])
            lo,hi=run.sdp.initial_box(instance,0)[0]
            run.require(lo<cap<=hi and path.name==f"{cap.numerator}_{cap.denominator}.json.gz"
                        and not data["proof"].get("maximum_edge"),"unrelated diameter cap")
            box=((lo,cap),)*run.EDGE_COUNT
            floor=run.colored_floor(instance,0,box,data["proof"])
            run.require(floor==F(data["floor"]),"diameter cap floor differs")
            best=floor
            if 0 in diameter_values and cap<=intervals[0][1]:
                # The original sextic dual has one scalar term averaged over
                # all pairs. Its other rational bounds still hold on this cap.
                (orbit,domain,p,w,t,old),=small_diameter_terms
                run.require(len(orbit)==run.EDGE_COUNT,"unexpected all-strong edge orbits")
                inner=(domain[0],cap)
                new=run.marginal_floor(*inner,run.subinterval_polynomial(p,domain,inner),w,t)
                best=max(best,diameter_values[0],diameter_values[0]+new-old)
            return {"upper":str(cap),"direct_floor":str(floor),"floor":str(best)}
        add(path,cap_replay)
    histogram_path=run.ARCHIVES/"long_pair_counts.json.gz"
    if histogram_path.is_file():
        claimed=F(run.read_json(histogram_path)["floor"])
        if claimed>instance.U:
            symmetric[0]=histogram_path.name
        def replay_histogram(path,audit,claimed=claimed):
            rec=run.read_json(path)
            rows=rec["rows"]
            run.require(len(rows)==run.EDGE_COUNT+1,"incomplete long-pair counts")
            values=[]
            transformed=0
            gram_cache={}
            for count,row in enumerate(rows):
                outer,(parts,)=run.diameter_histogram(instance,count)
                run.require(sum(n for n,_,_ in parts)==run.EDGE_COUNT,"invalid long-pair masses")
                transformed+=audit_marginal_intervals(run,outer[0],parts)
                if row["kind"]=="scalar":
                    value=sum(n*run.POTENTIAL.energy_range(a,b)[0] for n,a,b in parts)
                elif row["kind"]=="diameter":
                    run.require(count==0 and 0 in diameter_values,"missing verified small diameter")
                    value=F(row["floor"])
                    run.require(value<=diameter_values[0],"small diameter floor too high")
                else:
                    run.require(row["kind"]=="moment","unknown histogram leaf")
                    value=run.colored_floor(instance,0,outer,row["proof"],histogram=count,gram_cache=gram_cache)
                run.require(value==F(row["floor"]),"long-pair cell floor differs")
                values.append(value)
            floor=min(values)
            run.require(floor==F(rec["floor"])==claimed,"histogram floor differs")
            moment_floors[0]=max(moment_floors.get(0,floor),floor)
            return {"counts":len(values),"cell_floors":list(map(str,values)),
                    "excluded_cells":sum(v>instance.U for v in values),"lower":str(floor),"marginal_interval_checks":transformed,
                    **colored_orbit_audit(run,instance,0,outer)}
        add(histogram_path,replay_histogram)

    shell_graphs = {}
    shell_counts = {}
    shell_paths = sorted((run.ARCHIVES/"shell_rank").glob("*.json.gz"))
    for path in sorted((run.ARCHIVES/"shell_prefixes").glob("*.json.gz")):
        add(path,partial(replay_shell_prefix,run,instance))
    shell_trees=sorted((run.ARCHIVES/"shell_trees").glob("*.json.gz"))
    covered_shells={}
    count_masks = {}
    if any(p.name.startswith("count_") for p in [*shell_paths,*shell_trees]):
        for g,_ in run.census.burnside_census(run.N,9):
            count_masks.setdefault(g.bit_count(),set()).add(g)
        shell_counts.update({k:(0,len(count_masks[k])) for k in range(1,10)})
    for path in shell_paths:
        kind,key = path.name.removesuffix(".json.gz").split("_")
        index=int(key)
        run.require(str(index)==key and ((kind=="count" and 1<=index<=9) or
                    (kind=="graph" and index in required and index!=0)), "invalid shell archive domain")
        domain=count_masks[index] if kind=="count" else {index}
        rows=run.read_json(path)
        run.require(rows and all(str(int(k))==k and int(k) in domain and F(row[1])>instance.U
                                for k,row in rows.items()), "unrelated shell exclusion")
        def shell_replay(path,audit,kind=kind,domain=domain):
            values=[]
            for key,(proof,claimed) in run.read_json(path).items():
                mask=int(key)
                box=(run.shell_box(instance,mask) if kind=="count" else run.sdp.initial_box(instance,mask))
                lower=run.shell_rank_floor(box,proof)
                run.require(lower==F(claimed) and lower>instance.U,"failed rank-three shell exclusion")
                values.append(lower)
            return {"excluded":len(values),"total":len(domain),"minimum_excluded_floor":str(min(values))}
        add(path,shell_replay)
        if kind=="count":
            shell_counts[index]=(len(rows),len(domain))
            covered_shells[index]=set(map(int,rows))
        else:
            shell_graphs[index]=path.name
    for path in shell_trees:
        kind,key,graph=path.name.removesuffix(".json.gz").split("_")
        index,mask=int(key),int(graph)
        run.require(str(index)==key and str(mask)==graph,"ambiguous shell tree name")
        if kind=="count":
            run.require(1<=index<=9 and mask in count_masks[index],"invalid shell tree root")
            covered=covered_shells.setdefault(index,set())
            run.require(mask not in covered,"repeated shell tree")
            covered.add(mask)
            shell_counts[index]=(len(covered),len(count_masks[index]))
            box=run.shell_box(instance,mask)
        else:
            run.require(kind=="graph" and mask==index and mask in required and mask!=0,"invalid physical shell tree")
            shell_graphs[mask]=path.name
            box=run.sdp.initial_box(instance,mask)
        add(path,partial(replay_shell_tree,run,instance,mask,box))
    physical_counts={}
    for path in sorted((run.ARCHIVES/"physical_shells").glob("*.json.gz")):
        graph,kind=path.name.removesuffix(".json.gz").split(".")
        mask=int(graph)
        run.require(str(mask)==graph and mask in required and mask!=0,"invalid physical shell mask")
        covered=physical_counts.setdefault(mask,set())
        rows=run.read_json(path)
        if kind=="scalar":
            run.require(all(str(int(k))==k and 0<=int(k)<=run.EDGE_COUNT-mask.bit_count()
                            for k in rows),"invalid physical shell count")
            def physical_scalar(path,audit,mask=mask):
                for k,(h,claimed) in run.read_json(path).items():
                    lower=run.physical_shell_scalar(instance,mask,int(k),h)
                    run.require(lower==F(claimed) and lower>instance.U,"failed physical shell count")
                return {"excluded_counts":sorted(map(int,run.read_json(path)))}
            covered.update(map(int,rows))
            add(path,physical_scalar)
        else:
            k=int(kind)
            run.require(str(k)==kind and 0<=k<=3,"invalid marked strong-edge count")
            reps=set(run.physical_shell_orbits(mask,k))
            run.require(rows and all(str(int(x))==x and int(x) in reps for x in rows),
                        "unknown marked strong-edge orbit")
            if len(rows)==len(reps):
                covered.add(k)
            def physical_rank(path,audit,mask=mask,total=len(reps)):
                data=run.read_json(path)
                for key,(proof,claimed) in data.items():
                    lower=run.shell_rank_floor(run.physical_shell_box(instance,mask,int(key)),proof)
                    run.require(lower==F(claimed) and lower>instance.U,"failed marked strong-edge exclusion")
                return {"excluded":len(data),"total":total}
            add(path,physical_rank)
    for mask,covered in physical_counts.items():
        if len(covered)==run.EDGE_COUNT-mask.bit_count()+1:
            shell_graphs[mask]="physical_shells"
    new_shell_graphs=set(shell_graphs)-symmetric.keys()
    symmetric.update(shell_graphs)
    if shell_counts and histogram_path.exists():
        histogram_rows=run.read_json(histogram_path)["rows"]
        if all(F(row["floor"])>instance.U or (k in shell_counts and shell_counts[k][0]==shell_counts[k][1])
               for k,row in enumerate(histogram_rows)):
            if 0 not in symmetric:
                new_shell_graphs.add(0)
            symmetric[0]="shell_rank"

    rigidity = None
    if run.RIGIDITY.exists():
        rigidity = run.read_json(run.RIGIDITY)
        run.require((rigidity["bits"], rigidity["slices"], F(rigidity["R_max"])) == (160, 32, run.RADIUS),
                    "unexpected rigidity parameters")
        certificate = run.loc.verify_rigidity_ball(rigidity, run.POTENTIAL)
        krawczyk = rigidity["krawczyk"]
        run.require(F(krawczyk["threshold"]) == instance.U and certificate.radius == run.RADIUS,
                    "rigidity proof uses an unrelated threshold")
        def rigidity_replay(path, audit):
            run.require(run.read_json(path) == rigidity, "rigidity archive changed during replay")
            return {k:rigidity[k] for k in ("R_max","lambda_0","epsilon_max","D_max")}
        add(run.RIGIDITY, rigidity_replay)
    if run.RIGIDITY_EXTENSION.is_file():
        run.require(rigidity is not None, "extension lacks initial Krawczyk reference")
        def replay_extension(path,audit):
            extended = run.read_json(path)
            run.require(extended["krawczyk"] == rigidity["krawczyk"]
                        and F(extended["R_max"]) > F(rigidity["R_max"]), "invalid rigidity extension")
            run.loc.verify_rigidity_ball(extended,run.POTENTIAL)
            return {k:extended[k] for k in ("R_max","epsilon_max","D_max","lambda_0")}
        add(run.RIGIDITY_EXTENSION,replay_extension)
    if run.RADIAL_BALL.is_file():
        def radial_ball_replay(path,audit):
            row=run.read_json(path)
            bound=run.evaluate_secant(row)
            run.require("radius" in row and F(row["radius"])>F(rigidity["R_max"])
                        and bound<=F(rigidity["D_max"]),"radial ball misses baseline rigidity")
            return {**row,**audit_radial_rigidity(run,row)}
        add(run.RADIAL_BALL,radial_ball_replay)
    if run.SECANT_BALL.is_file():
        def secant_ball_replay(path,audit):
            row=run.read_json(path)
            value=run.evaluate_secant(row)
            run.require(value is not None and value==F(row["distance_upper"]) and
                        value<=F(rigidity["D_max"]),"secant ball does not reach baseline rigidity")
            checks=(audit_transverse_ball(run,setup) if "transverse_multiplier" in row else
                    audit_secant_ball(run,F(row["limit"]),F(row["theta"])))
            return {**row,"cartesian_audit":checks}
        add(run.SECANT_BALL,secant_ball_replay)
    if run.ORDERED_BOX.is_file():
        def ordered_bounds(path,audit):
            tables_and_deletions(path.with_name(run.TABLES.name),audit)
            root=run.candidate_root(instance,candidate,setup["witness"])
            box=root.box
            history=run.read_json(path)
            for row in history:
                rounds=row.get("orbit_rounds",0)
                run.require(type(rounds) is int and rounds>=0,"invalid ordered orbit premise")
                if rounds:
                    outer_history=replay_extrema(path.with_name(f"{candidate}.extrema.json.gz"),audit,candidate)
                    run.require(rounds<len(outer_history) and outer_history[rounds] is not None,
                                "missing candidate orbit support")
                    box=tuple((max(a,c),min(b,d)) for (a,b),(c,d) in zip(box,outer_history[rounds],strict=True))
                model=run.candidate_bound_model(setup,box,bounds)
                audit(model)
                new=list(model.box if row.get("use_model_support") is True else box)
                for e,sign,declared,proof in row["proofs"]:
                    run.require(type(e) is int and 0<=e<run.EDGE_COUNT and sign in (-1,1)
                                and proof["farkas"] is False,"invalid ordered candidate extremum")
                    checked=run.sdp.replay_certificate(model,proof,objective={model.variables["s"][e]:sign})
                    value=F((checked*(1<<24)).__floor__(),1<<24)
                    run.require(str(value)==declared,"ordered edge bound differs")
                    a,b=new[e]
                    new[e]=(max(a,value),b) if sign==1 else (a,min(b,-value))
                box=run.base.contract_geometry(run.N,tuple(new),root.order)
                run.require(box is not None and row["box"]==[list(map(str,v)) for v in box],
                            "ordered candidate support differs")
            return {"rounds":len(history),"improved_bounds":sum(len(r["proofs"]) for r in history)}
        add(run.ORDERED_BOX,ordered_bounds)
    if run.NEWTON.is_file():
        def force_inverse(path,audit):
            row = run.read_json(path)
            run.require(row["bits"]==run.NEWTON_BITS and len(row["P"])==run.EDGE_COUNT
                        and all(len(v)==len(run.force_equations()) and all(type(a) is int for a in v)
                                for v in row["P"]), "invalid force inverse")
            return {"rows":run.EDGE_COUNT,"columns":len(run.force_equations())}
        add(run.NEWTON,force_inverse)
    if run.PREFIX.is_file():
        run.require(rigidity is not None,"candidate prefix lacks a rigidity ball")
        def candidate_prefix(path,audit):
            archive=run.read_json(run.PREFIX)
            for piece in run.localization_extensions():
                extension=run.read_json(piece)
                run.require(not extension.keys() & archive["nodes"].keys(),"candidate extension replaces a base node")
                if len(extension)==1:
                    archive["nodes"].update(dict.fromkeys(extension,piece))
                else:
                    archive["nodes"].update(extension)
                del extension
            return replay_localization_prefix(run,instance,setup,rigidity,archive=archive,audit=audit)
        add(run.PREFIX,candidate_prefix)
        for piece in run.localization_extensions():
            add(piece,lambda path,audit: {"added_nodes":len(run.read_json(path))})
    if run.CANDIDATE.exists():
        run.require(rigidity is not None, "localization lacks separate rigidity certificate")
        add(run.CANDIDATE, partial(replay_localization, run, instance, setup, rigidity))

    missing = sorted(required - claimed_deletions - claimed_caps - exclusions.keys() - symmetric.keys() - extrema_excluded - root_exclusions - polished - diameter_excluded - weighted_exclusions - chain_exclusions - partition_modes.keys())
    complete = not missing and run.CANDIDATE.exists() and run.DELETIONS.exists()
    run.require(complete or partial_allowed,
                f"incomplete proof: {len(missing)} non-candidate graphs open, "
                f"candidate archive present={run.CANDIDATE.exists()}")
    if partial_allowed:
        manifest = run.ARCHIVES.parent / MANIFEST.name
        progress_manifest = master.write_manifest(run.ARCHIVES,manifest)
        audit = master.verify_all(run.ARCHIVES,manifest,callbacks,[(run.POTENTIAL,run.D)])
    else:
        if seal:
            with TemporaryDirectory(dir=RESULTS) as directory:
                proposed = Path(directory) / MANIFEST.name
                proposed_inventory = master.write_manifest(run.ARCHIVES, proposed)
                audit = master.verify_all(run.ARCHIVES, proposed, callbacks, [(run.POTENTIAL, run.D)])
                master.verify_manifest(run.ARCHIVES, proposed)
        else:
            audit = master.verify_all(run.ARCHIVES, MANIFEST, callbacks, [(run.POTENTIAL, run.D)])

    run.require({int(mask) for mask in deletions} == claimed_deletions, "deletion coverage differs")
    run.require({int(mask) for mask in cap_deletions} == claimed_caps, "cap coverage differs")
    stages = dict.fromkeys(("subcluster_deletion", "capped_subclusters", *run.STAGES), 0)
    stages.update(Counter(exclusions.values()))
    stages["subcluster_deletion"] = len(deletions)
    stages["capped_subclusters"] = len(claimed_caps - exclusions.keys())
    unique_symmetric=symmetric.keys()-exclusions.keys()-claimed_deletions-claimed_caps
    stages["symmetric_moments"] = len(unique_symmetric-new_shell_graphs)
    stages["shell_geometry"] = len(unique_symmetric & new_shell_graphs)
    stages["extremal_contraction"] = len(extrema_excluded - symmetric.keys() - exclusions.keys()
                                        - claimed_deletions - claimed_caps)
    stages["force_root"] = len(root_exclusions - extrema_excluded - symmetric.keys()
                               - exclusions.keys() - claimed_deletions - claimed_caps)
    stages["polished"] = len(polished - root_exclusions - extrema_excluded - symmetric.keys()
                             - exclusions.keys() - claimed_deletions - claimed_caps)
    stages["diameter_cover"]=len(diameter_excluded - polished - root_exclusions - extrema_excluded
                                - symmetric.keys() - exclusions.keys() - claimed_deletions - claimed_caps)
    stages["seven_moment_fragments"]=len(weighted_exclusions - diameter_excluded - polished - root_exclusions
                                         - extrema_excluded - symmetric.keys() - exclusions.keys()
                                         - claimed_deletions - claimed_caps)
    stages["force_chains"]=len(chain_exclusions - weighted_exclusions - diameter_excluded - polished
                               - root_exclusions - extrema_excluded - symmetric.keys() - exclusions.keys()
                               - claimed_deletions - claimed_caps)
    unique_partitions=(partition_modes.keys()-claimed_deletions-claimed_caps-exclusions.keys()-symmetric.keys()
                       -extrema_excluded-root_exclusions-polished-diameter_excluded-weighted_exclusions-chain_exclusions)
    stages["force_tree"]=sum(partition_modes[g]=="force" for g in unique_partitions)
    stages["colored_tree"]=sum(partition_modes[g]=="colored" for g in unique_partitions)
    if len(diameter_values)==len(intervals):
        floor=min(diameter_values.values())
        moment_floors[0]=max(floor,moment_floors.get(0,floor))
    shell_coverage=[]
    histogram=audit["replays"].get(histogram_path.name)
    if histogram:
        for k,raw in enumerate(histogram["cell_floors"]):
            lower=F(raw)
            excluded,total=shell_counts.get(k,(0,len(count_masks.get(k,()))))
            if total and excluded==total:
                names=[p for p in audit["replays"] if p==f"shell_rank/count_{k}.json.gz"
                       or p.startswith(f"shell_trees/count_{k}_")]
                lower=max(lower,min(F(audit["replays"][p]["minimum_excluded_floor"]) for p in names))
            shell_coverage.append({"count":k,"floor":str(lower),"excluded":lower>instance.U or bool(total and excluded==total)})
        floor=min(F(row["floor"]) for row in shell_coverage)
        moment_floors[0]=max(floor,moment_floors.get(0,floor))
    location = audit["replays"].get(run.CANDIDATE.name) or audit["replays"].get(run.PREFIX.name)
    if location is None and partial_allowed and rigidity is not None:
        location = replay_localization_prefix(run, instance, setup, rigidity)
    radial=audit["replays"].get(run.RADIAL_BALL.name)
    if location is not None and radial is not None:
        location=dict(location,radial_R_max=radial["radius"],radial_distance_limit=radial["limit"])
    assert_no_clarabel()
    # Every pair occurs six times among the eight one-vertex deletions.
    deletion_floor = descent_floor
    graph_floors = {
        g: max(deletion_floor, weighted.get(g, deletion_floor), moment_floors.get(g, deletion_floor),
               root_floors.get(g, deletion_floor))
        for g in [*missing, candidate]
    }
    if run.CANDIDATE.name in audit["replays"]:
        graph_floors[candidate]=max(graph_floors[candidate],min(instance.U,F(location["energy"][0])))
    sublevel_floor = min(graph_floors.values())
    dsdp_imported=any(name.partition(".")[0] in ("cvxopt","dsdp") for name in sys.modules)
    run.require(not dsdp_imported and EXP_CALLS == 0, "numerical solver or floating exponential during replay")
    report = {
        "status": "verified" if complete else "partial", "clarabel_imported": False,
        "dsdp_imported":dsdp_imported, "math_exp_calls": EXP_CALLS, "total_failures": audit["total_failures"],
        "U_8": str(run.UPPER),
        "L_8_proved": str(run.base.round_down(F(location["energy"][0]) if complete else sublevel_floor)),
        "unrounded_lower_bound": location["energy"][0] if complete else str(sublevel_floor),
        "prior_bounds": {str(k):str(v) for k,v in floors.items()},
        "deletion_descent_floor":str(descent_floor),
        "r_min": str(instance.r_min), "D_8": str(instance.diameter), "tau": str(run.TAU),
        "support_r_min": str(support_cut) if support_cut is not None else None,
        **census_details, "candidate_mask": candidate, "noncandidate_stages": stages,
        "noncandidate_excluded": sum(stages.values()), "open_non_candidate": missing,
        "sublevel_graph_lower_bounds": {str(g): str(v) for g, v in graph_floors.items()},
        "localization": location,
        "reference_orbits_ordered": location["reference_orbits_ordered"] if location else None,
        "global_optimality_proved": complete, "uniqueness_proved": complete,
        "R_max": (audit["replays"].get(run.RADIAL_BALL.name,{}).get("radius") or
                  (audit["replays"].get(run.RIGIDITY_EXTENSION.name,rigidity) or {}).get("R_max")),
        "Krawczyk_contraction": rigidity["krawczyk"]["contraction_inf"] if rigidity else None,
        "sha256_manifest_count": audit["sha256_verified"],
        "virtual_separation":audit["replays"][run.SEPARATION.name],
        "threshold_examples": threshold_examples(run,setup) if rigidity else None,
        "all_strong_seven_witness":all_strong_seven_witness(run,instance),
        "row_soundness": audit["row_soundness"], "separation_identities": audit["separation_identities"],
        "area_gram_audit": audit_area_gram(run),
        "localized_gram_audit": audit_local_gram(run,instance,setup),
        "distance_force_audit":audit_force_field(run,setup),
        "archive_box_audit": audit["archive_box_audit"], "threads": audit["threads"],
        "invariant_moments": {name:value for name,value in audit["replays"].items()
                              if name.endswith((".symmetric.json.gz",".force_floor.json.gz",".moment_floor.json.gz",".moment_cover.json.gz",
                                                ".mean_cover.json.gz",".coarse_moment.json.gz",".slack_floor.json.gz",".angular_floor.json.gz"))},
        "sha256_verified_base_archives": base_archive_counts,
        "diameter_cell_floors":{str(i):str(v) for i,v in sorted(diameter_values.items())},
        "diameter_caps":{k:v for k,v in audit["replays"].items() if k.startswith("diameter_caps/")},
        "long_pair_counts":audit["replays"].get(histogram_path.name),
        "all_strong_shell_coverage":shell_coverage,
        "shell_rank":{k:v for k,v in audit["replays"].items() if k.startswith("shell_rank/")},
        "shell_topologies":{str(k):{"excluded":a,"total":b} for k,(a,b) in sorted(shell_counts.items())},
        "physical_shells":{k:v for k,v in audit["replays"].items() if k.startswith("physical_shells/")},
        "weak_triangle_plane_cover":audit["replays"].get(plane_path.name),
        "base_4_theorem":"MorseSeparationAndTransition.morse4_global_min_and_unique",
        "subclusters": audit["replays"].get(run.TABLES.name),
        "capped_subclusters": audit["replays"].get(run.CAPS.name),
        "seven_moment_fragments":audit["replays"].get(fragment_moment_path.name),
        "partition_trees":{k:v for k,v in audit["replays"].items() if k.startswith(("partitions/","partition_floors/"))},
        "force_contraction_chains":{k:v for k,v in audit["replays"].items() if k.startswith("force_chains/")},
        "radial_rigidity":audit["replays"].get(run.RADIAL_BALL.name),
        "secant_ball":audit["replays"].get(run.SECANT_BALL.name),
        "replay_wall_seconds": monotonic() - started, "peak_rss_kib": getrusage(RUSAGE_SELF).ru_maxrss,
    }
    run.require(sum(stages.values()) + len(missing) == len(required), "overlapping or missing graph count")
    run.require(F(report["L_8_proved"]) <= F(report["witness_energy"][1]) <= run.UPPER,
                "proved energy interval does not contain the witness upper bound")
    if partial_allowed:
        write_report(PROGRESS_MANIFEST, progress_manifest)
        # A digest inventory authenticates files, independently of the
        # mathematical coverage stated in the report. Never relabel a
        # concurrently changing live directory as the verified snapshot.
        live = RESULTS/"archives"
        if not REPORT.exists() and master._digests(master._archives(live)) == progress_manifest["archives"]:
            write_report(MANIFEST, progress_manifest)
    elif seal:
        with TemporaryDirectory(dir=RESULTS) as directory:
            confirmed = Path(directory)/MANIFEST.name
            run.require(master.write_manifest(run.ARCHIVES,confirmed)==proposed_inventory,
                        "archive inventory changed after replay")
            if MANIFEST.exists() and REPORT.exists():
                run.require(confirmed.read_bytes()==MANIFEST.read_bytes(),"previous seal differs")
            else:
                write_report(MANIFEST,proposed_inventory)
    write_report(PROGRESS if partial_allowed else REPORT, report)
    print(json.dumps(report, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--seal", action="store_true", help="seal and replay a complete archive inventory")
    mode.add_argument("--partial", action="store_true", help="report which available proofs replay")
    mode.add_argument("--incremental",action="store_true",help="extend the digest-matched Wave 3 replay")
    parser.add_argument("--replay-child", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.replay_child or (sys.flags.no_site and sys.dont_write_bytecode):
        replay(args.seal, args.partial or args.incremental,args.incremental)
        return
    command = [sys.executable, "-B", "-S", str(Path(__file__).resolve()), "--replay-child"]
    if args.seal:
        command.append("--seal")
    if args.partial:
        command.append("--partial")
    if args.incremental:
        command.append("--incremental")
    subprocess.run(command, env=os.environ | THREADS, check=True)


if __name__ == "__main__":
    main()
