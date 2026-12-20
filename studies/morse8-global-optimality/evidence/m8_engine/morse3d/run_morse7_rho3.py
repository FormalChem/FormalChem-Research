"""Construct M7(3) certificates at the two-fifths weak-edge threshold."""
import argparse
from copy import copy
from collections import defaultdict, deque
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import replace
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import gzip
import heapq
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path
from resource import RLIMIT_AS, getrlimit, setrlimit
from time import monotonic
import subprocess
import sys

import run_morse_base as base
from Conjectures.MorseAnd2DLJ.m8_engine.core import separation
from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import assert_no_clarabel

HERE = Path(__file__).resolve().parent
OUT = HERE / "results_m7_rho3"
ARCHIVES = OUT / "archives"
TAU = F(2, 5)
POT = base.MorseSpec(3)
LOWER = {**base.START_BOUNDS, 5: F(-4649750253, 500000000), 6: F(-541769151, 40000000)}
SETUP = ARCHIVES / "setup.json.gz"
BALL = ARCHIVES / "rigidity.json.gz"
CAND = ARCHIVES / "candidate.json.gz"


def write_archive(path, row, *, compression=9):
    def write(stream):
        with gzip.GzipFile(fileobj=stream, mode="wb", filename="", mtime=0, compresslevel=compression) as data:
            data.write(json.dumps(row, separators=(",", ":")).encode())
    base.atomic_archive(path, write)


def read_archive(path):
    with gzip.open(path, "rt") as source:
        return json.load(source)


def auxiliary_comparison(rlo, diameter, upper):
    """Five outer triangles, ten background pairs, and two auxiliary L6 bounds."""
    import morse3_separation as virtual
    params = virtual.PARAMS
    radial = virtual.radial_comparison(rlo, params)
    I, one = virtual.I, virtual.ONE
    sigma, c, kappa, delta, theta, weight = (I.rational(F(params[key])) for key in
        ("sigma", "c", "kappa", "delta", "theta", "axial_weight"))
    bg = c*I.rational(LOWER[6])-10*delta
    target = F(8089, 10000)

    def floor(r, x, t):
        diff = t*(2*x+t)
        z, h = x+t, (one-diff).half()
        a, b = r*x, r*z
        v0, f0 = virtual.vf(r)
        va, fa = virtual.vf(a)
        vb, fb = virtual.vf(b)
        common = x.square() - theta*(one-theta)
        virtual_pairs = [virtual.vf(kappa*r*(common+fraction*diff).sqrt())[0]
                         for fraction in (theta, one-theta)]
        single = va+vb+sigma*(a*fa+b*fb)+weight*((h/x)*fa+((one-h)/z)*fb)
        single -= c*sum(virtual_pairs).half()
        return (bg+v0+(sigma*r+2*weight)*f0+5*single).lo

    triangles = virtual.split_cover((I.rational(rlo, target), I.rational(1, diameter/rlo),
                                     I.rational(0, 1)), floor, I.rational(upper).hi,
                                    (5, 1, 1), 2000000)
    return dict(target=str(target), initial_radius=str(rlo), radial=radial, triangles=triangles,
                parameters=params)


def setup():
    assert_no_clarabel()
    survey = json.loads((HERE.parent / "recon/landscape_survey.json").read_text())
    minimum = next(r["minimum"] for r in survey["morse_3d"] if r["n"] == 7 and r["rho"] == 3)
    points, mask = base.canonical_witness(minimum["coordinates_extended_precision"], POT, TAU)
    upper = base.round_down(F(minimum["energy_extended_precision"])) + F(1, base.SCALE)
    witness = base.localization.certify_witness(points, POT, upper)
    # The radial proof itself is threshold independent. Recompute the root brackets
    # at the requested threshold and check every inequality with the proved floors.
    _, raw = json.loads((base.case_path(3, 7) / "support_separation.json").read_text())
    short, weak = POT.weak_edge_root_brackets(TAU)
    sep = replace(base.read_separation(raw), short_root_upper=short.bounds()[1],
                  weak_root_lower=weak.bounds()[0], weak_root_upper=weak.bounds()[1])
    separation.replay_separation(3, 7, POT, upper, LOWER, TAU, sep)
    base.require(sep.excludes_short_weak_edges, "unresolved short branch")
    limit = base.weak_edge_limit(7, upper, TAU)
    graphs = base.census.burnside_census(7, limit)
    survivors, deletions = base.census.filter_by_deletion(7, graphs, TAU, upper, LOWER)
    case = dict(rho=3, n=7, tau=str(TAU), U=str(upper), weak_mask=mask, witness=points,
                witness_energy_upper=str(witness.bounds()[1]), separation=base.separation_json(sep),
                census=[list(g) for g in graphs], max_weak_edges=limit,
                deletions=base.deletion_json(deletions),
                prior_lower_bounds={str(k): str(v) for k, v in LOWER.items()})
    base.require(mask in {g.mask for g in survivors}, "candidate missing")
    write_archive(SETUP, case)
    return case


def instance(case):
    sep = base.read_separation(case["separation"])
    return base.InstanceSpec(3, 7, "morse", F(3), F(case["U"]), TAU, sep.r_min, sep.diameter, True)


def construct_ball(case):
    kraw = base.localization.certify_krawczyk(case["witness"], POT, F(case["U"]))
    _, ball = base.localization.certify_rigidity_ball(kraw, POT)
    for _ in range(6):
        try:
            _, bigger = base.localization.certify_rigidity_ball(kraw, POT, radius=F(ball["R_max"])*F(5, 4))
        except ValueError:
            break
        ball = bigger
    write_archive(BALL, ball)


def survivor_masks(case):
    deleted = {row[0] for row in case["deletions"]}
    return [m for m, _ in case["census"] if m not in deleted]


def fragment_keys(case):
    from Conjectures.MorseAnd2DLJ.m8_engine.lj2d.verify_lj2d_8 import induced
    return sorted({(size, graph) for mask in survivor_masks(case)
                   for size, graph, _ in induced(7, mask, (5, 6))})


def fragment_model(inst, size, graph):
    # The induced R^3 cloud inherits edge intervals but has no equilibrium condition.
    child = replace(inst, n=size, is_stationary=False)
    model = base.sdp.make_model(child, graph, is_stationary=False, order_rlt=True)
    return base.with_integrated_pair_rows(model)


def fragment_table(case):
    inst = instance(case)
    records = []
    for size, graph in fragment_keys(case):
        model = fragment_model(inst, size, graph)
        result = base.sdp.solve(model, seconds=3)
        floor = max(LOWER[size], -comb(size, 2)+(1-TAU)*graph.bit_count())
        proof = None
        if result.certificate and (result.certificate["farkas"] or result.lower > floor):
            proof = result.certificate
            floor = None if proof["farkas"] else max(floor, base.round_down(result.lower))
        records.append(dict(n=size, mask=graph, lower=None if floor is None else str(floor), proof=proof))
    write_archive(ARCHIVES / "subclusters.json.gz", records)
    return records


def fragment_rows(model, records):
    from Conjectures.MorseAnd2DLJ.m8_engine.lj2d.verify_lj2d_8 import induced
    floors = {(r["n"], r["mask"]): r["lower"] for r in records}
    rows = []
    for size, graph, keep in induced(7, model.weak_mask, (5, 6)):
        bound = floors[size, graph]
        if bound is None:
            rows.append(base.ExactRow({}, -1, "infeasible_induced_fragment"))
            break
        if F(bound) <= LOWER[size]:
            continue
        terms = {j: -c for e in keep for j, c in base.sdp._energy_terms(model.variables, e)}
        rows.append(base.ExactRow(terms, -F(bound), "induced_fragment_energy"))
    return replace(model, inequalities=model.inequalities+tuple(rows))


def strengthened_model(inst, graph, records, cuts):
    state = base.SearchState.start(inst, graph)
    box = base.exclusion_support(inst, graph, state.frontier[0][2], state.order, rank=True,
                                 prior=LOWER, radon=True)
    base.require(box is not None, "empty root support")
    model = fragment_rows(base.force_model(inst, graph, box, state.order, (), LOWER, True), records)
    pivots = tuple((lo+hi)/2 for lo, hi in box)
    model = replace(model, inequalities=model.inequalities+base.sdp.curved_force_rows(model, pivots))
    if cuts:
        model = replace(model, inequalities=model.inequalities+
                        tuple(base.sdp.exact_rank_row(model, cut) for cut in cuts))
    return model


def strengthened_root(case, graph, records):
    inst = instance(case)
    cuts = []
    for _ in range(5):
        model = strengthened_model(inst, graph, records, cuts)
        result = base.sdp.solve(model, seconds=3)
        if result.certificate and (result.certificate["farkas"] or result.lower > inst.U):
            write_archive(ARCHIVES / f"{graph}.fragment.json.gz", dict(cuts=cuts, proof=result.certificate))
            return True
        new = base.sdp.spectral_cuts(model, result.primal)
        if not new:
            break
        cuts.extend(new)
    return False


def contraction_model(inst, mask, box, records, frame_points=None):
    # No order restriction. Each automorphism transports a single-edge bound
    # to its whole orbit, without asserting symmetry of a physical configuration.
    model = fragment_rows(base.force_model(inst, mask, box, (), (), LOWER, True), records)
    ceiling = base.ExactRow(base.sdp.energy_objective(model), inst.U, "sublevel_energy")
    curved = base.sdp.curved_force_rows(model, tuple((lo+hi)/2 for lo, hi in box))
    model = replace(model, inequalities=(*model.inequalities, ceiling, *curved))
    if frame_points is not None:
        model = frame_rank_model(with_force_residuals(model), frame_points)
    return model


def edge_orbits(mask):
    group = base.localization._graph_actions(7, mask)
    return sorted({tuple(sorted({p[i] for p in group})) for i in range(21)})


def apply_contraction(box, orbit, sign, lower):
    if sign == 1:
        value = F((lower*2**22).__floor__(), 2**22)
        for e in orbit:
            box[e] = max(box[e][0], value), box[e][1]
    else:
        value = -F((lower*2**22).__floor__(), 2**22)
        for e in orbit:
            box[e] = box[e][0], min(box[e][1], value)


def contract_case(case, mask, records, rounds, refine=False):
    inst = instance(case)
    box = base.sdp.initial_box(inst, mask)
    orbits = edge_orbits(mask)
    path = contraction_path(mask)
    history = []
    refined_from = None
    if path.exists():
        saved = read_archive(path)
        history = saved["history"]
        refined_from = saved.get("refined_from")
        box = tuple((F(a), F(b)) for a, b in saved["box"])
        if any(a>b for a,b in box) or any(p["farkas"] for row in history for _,_,p in row):
            return None
    if refine and refined_from is None:
        refined_from = len(history)
    points = tuple(tuple(map(F, p)) for p in case["witness"])
    for i in range(len(history), rounds):
        refined = refined_from is not None and i >= refined_from
        model = contraction_model(inst, mask, box, records, points if refined else None)
        new = list(box)
        receipts = []
        for orbit in orbits:
            for sign in (-1, 1):
                result = base.sdp.solve(model, seconds=14 if refined else 3,
                                        objective={model.variables["s"][orbit[0]]: sign})
                if result.certificate is None:
                    continue
                if result.certificate["farkas"]:
                    receipts.append([orbit[0], sign, result.certificate])
                    break
                old = new[orbit[0]]
                apply_contraction(new, orbit, sign, result.lower)
                if new[orbit[0]] != old:
                    receipts.append([orbit[0], sign, result.certificate])
            if any(a>b for a,b in new) or (receipts and receipts[-1][2]["farkas"]):
                break
        history.append(receipts)
        data = dict(mask=mask, history=history, box=[[str(a), str(b)] for a,b in new])
        if refined_from is not None:
            data["refined_from"] = refined_from
        write_archive(path, data)
        print(f"contraction {mask} round {i+1}: " +
              str([(round(float(new[g[0]][0]), 5), round(float(new[g[0]][1]), 5)) for g in orbits]),
              flush=True)
        box = tuple(new)
        if any(a > b for a, b in box) or (receipts and receipts[-1][2]["farkas"]):
            return None
        if not receipts:
            break
    return box


def contraction_path(mask):
    return ARCHIVES / f"{mask}.contraction.json.gz"


def node_support(inst, mask, box, order, outer):
    clipped = tuple((max(a, c), min(b, d)) for (a, b), (c, d) in zip(box, outer, strict=True))
    if any(a > b for a, b in clipped):
        return None
    for _ in range(3):
        narrowed = base.exclusion_support(inst, mask, clipped, order, rank=True, prior=LOWER, radon=True)
        if narrowed is None or narrowed == clipped:
            return narrowed
        clipped = narrowed
    return clipped


def node_model(inst, mask, box, order, records, cuts):
    model = fragment_rows(base.force_model(inst, mask, box, order, cuts, LOWER, True), records)
    curved = base.sdp.curved_force_rows(model, tuple((lo + hi)/2 for lo, hi in box))
    return replace(model, inequalities=(*model.inequalities, *curved))


@lru_cache(maxsize=1024)
def gamma_residual(lo, hi):
    """Enclose gamma(q) - slope*q on the whole edge interval."""
    endpoints = [POT.gamma_interval(base.Interval.rational(q)).bounds()[0] for q in (lo, hi)]
    slope = F(round((endpoints[1] - endpoints[0])/(hi - lo) * 4096), 4096) if hi > lo else F(0)
    coeff = (-slope, 0, 0, 0, 1, 0)
    lower = -base.morse_lift_upper(POT, lo, hi, tuple(-a for a in coeff))
    upper = base.morse_lift_upper(POT, lo, hi, coeff)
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
def reference_frame(points):
    """Three fixed rational weight vectors with zero sum."""
    n = len(points)
    frame = []
    for coord in zip(*points, strict=True):
        mean = sum(coord)/n
        v = [x-mean for x in coord]
        for u in frame:
            weight = sum(a*b for a,b in zip(u,v))/sum(a*a for a in u)
            v = [b-weight*a for a,b in zip(u,v)]
        norm = base.Interval.rational(sum(a*a for a in v)).sqrt().bounds()[1]
        v = [F(round(256*a/norm), 256) for a in v]
        frame.append(tuple(a-sum(v)/n for a in v))
    return tuple(frame)


def frame_rank_model(model, points):
    # With centered vertex weights u, v the physical dot product equals
    # -u^T D v/2 for the squared distance matrix D.
    n = model.instance.n
    pairs = base.census.edges(n)
    def dot(u, v):
        return tuple(-(u[i]*v[j]+u[j]*v[i])/2 for i,j in pairs)

    frame = reference_frame(points)
    coeffs = [dot(frame[i], frame[j]) for i in range(3) for j in range(i,3)]
    matrices = []
    # For a Rayleigh direction t, write h_i = sum_k t_k u_ki. Its quadratic
    # form is -sum h_i*h_j*q_ij. Only the signs of the seven h_i determine
    # its minimizing box corner. A simultaneous sign flip leaves it unchanged.
    for signs in range(1 << (n-1)):
        corner = [bounds[((signs >> i) & 1) == ((signs >> j) & 1)]
                  for (i,j),bounds in zip(pairs,model.box)]
        matrices.append(tuple(sum(a*b for a,b in zip(coeff,corner)) for coeff in coeffs))
    def positive(alpha):
        for a,b,c,d,e,f in matrices:
            a,d,f = a-alpha,d-alpha,f-alpha
            minor = a*d-b*b
            if a <= 0 or minor <= 0 or minor*f+2*b*c*e-a*e*e-d*c*c <= 0:
                return False
        return True
    if not positive(0):
        return model
    low, high = F(0), min(row[0] for row in matrices)
    for _ in range(8):
        mid = (low+high)/2
        if positive(mid):
            low = mid
        else:
            high = mid
    alpha = F((low*4096).__floor__(),4096)
    # The three frame vectors span physical R^3. A A^T and A^T A
    # have the same eigenvalues, so B^T (A^T A - alpha I) B is PSD.
    directions = [tuple(F(int(k == i)-int(k == n-1)) for k in range(n)) for i in range(n-1)]
    projections = [[dot(u,v) for u in frame] for v in directions]
    vs = model.variables
    entries = []
    for i,v in enumerate(directions):
        for j in range(i,len(directions)):
            terms = [(s,-alpha*c) for s,c in zip(vs["s"],dot(v,directions[j]))]
            for (e,f), k in base.sdp._lift_indices(len(pairs)).items():
                value = sum(a[e]*b[f] + (e!=f)*a[f]*b[e]
                            for a,b in zip(projections[i],projections[j]))
                if value:
                    terms.append((vs["W"][k],value))
            entries.append(base.sdp._row(terms))
    cone = base.sdp.PSDConeSpec("compression",len(directions),tuple(entries))
    return replace(model, psd_cones=(*model.psd_cones,cone))


def ordered_model(inst, mask, box, order, records):
    model = with_force_residuals(node_model(inst, mask, box, order, records, ()))
    ceiling = base.ExactRow(base.sdp.energy_objective(model), inst.U, "sublevel_energy")
    return replace(model, inequalities=(*model.inequalities, ceiling))


def ordered_contraction(case, mask, records, edges, rounds):
    inst = instance(case)
    order = base.SearchState.start(inst, mask).order
    path = ARCHIVES / f"{mask}.ordered.json.gz"
    outer_archive = read_archive(contraction_path(mask))
    outer = tuple((F(a), F(b)) for a, b in outer_archive["box"])
    record = dict(mask=mask, outer_rounds=len(outer_archive["history"]), history=[], empty=False)
    box = node_support(inst, mask, outer, order, outer)
    if path.exists():
        record = read_archive(path)
        base.require(record["outer_rounds"] == len(outer_archive["history"]), "different initial ordered support")
        if record["empty"]:
            return
        box = tuple((F(a),F(b)) for a,b in record["box"])
    for i in range(len(record["history"]), rounds):
        model = ordered_model(inst, mask, box, order, records)
        new = list(box)
        receipts = []
        empty = False
        for e in edges:
            for sign in (-1,1):
                result = base.sdp.solve(model, seconds=12, objective={model.variables["s"][e]:sign})
                proof = result.certificate
                if proof is None:
                    continue
                if proof["farkas"]:
                    receipts.append([e,sign,proof])
                    empty = True
                    break
                before = new[e]
                apply_contraction(new,(e,),sign,result.lower)
                if new[e] != before:
                    receipts.append([e,sign,proof])
                if new[e][0] > new[e][1]:
                    empty = True
                    break
            if empty:
                break
        box = None if empty else node_support(inst, mask, tuple(new), order, outer)
        record["history"].append(receipts)
        record.update(empty=box is None, box=None if box is None else [[str(a),str(b)] for a,b in box])
        write_archive(path, record, compression=3)
        print(f"ordered {mask} round {i+1}, improvements={len(receipts)}, empty={box is None}", flush=True)
        if box is None or not receipts:
            break


def secondary_children(box, group, chosen, cut):
    """Cover both sides on each chosen edge modulo the remaining symmetries."""
    base.require(1 <= len(chosen) <= 12 and len(set(chosen)) == len(chosen)
                 and all(0 <= e < len(box) and box[e][0] < cut < box[e][1] for e in chosen),
                 "invalid secondary split")
    fixed = tuple(p for p in group if {p[e] for e in chosen} == set(chosen))
    unseen = set(range(1 << len(chosen)))
    indices = {e:i for i,e in enumerate(chosen)}
    while unseen:
        rep = min(unseen)
        far = {e for i,e in enumerate(chosen) if (rep>>i)&1}
        images = [(p,sum(1<<indices[p[e]] for e in far)) for p in fixed]
        unseen.difference_update(value for _,value in images)
        child = list(box)
        for e in chosen:
            lo,hi = child[e]
            child[e] = (cut,hi) if e in far else (lo,cut)
        yield rep,tuple(child),tuple(p for p,value in images if value == rep)


def secondary_model(inst, mask, box, group, transported, records):
    possible = [b for b in transported if all(c <= y and x <= d for (x,y),(c,d) in zip(b,box))]
    if not possible:
        return None
    box = tuple((max(a,min(p[i][0] for p in possible)), min(b,max(p[i][1] for p in possible)))
                for i,(a,b) in enumerate(box))
    chain = []
    for e in sorted(range(len(box)),key=lambda i: (-(box[i][1]-box[i][0]),i)):
        chain.extend((e,f) for f in sorted({p[e] for p in group}-{e}))
        group = tuple(p for p in group if p[e]==e)
    support = node_support(inst,mask,box,tuple(chain),box)
    if support is None:
        return None
    model = with_force_residuals(node_model(inst,mask,support,(),records,()))
    s,W = model.variables["s"],model.variables["W"]
    lifts = base.sdp._lift_indices(len(box))
    rows = []
    for i,j in chain:
        rows.append(base.ExactRow({s[j]:1,s[i]:-1},0,"secondary_order"))
        for k,(lo,hi) in enumerate(support):
            ik,jk = (W[lifts[min(k,e),max(k,e)]] for e in (i,j))
            rows.extend((base.sdp._row(((jk,1),(ik,-1),(s[i],lo),(s[j],-lo)),0,"secondary_order_product"),
                         base.sdp._row(((ik,1),(jk,-1),(s[i],-hi),(s[j],hi)),0,"secondary_order_product")))
    for orbit in (edge_orbits(mask) if len(possible)>1 else ()):
        for size in range(2,min(len(orbit),4)+1):
            for subset in combinations(orbit,size):
                for sign in (-1,1):
                    cap = max(sum(sign*b[e][sign>0] for e in subset) for b in possible)
                    if cap < sum(sign*support[e][sign>0] for e in subset):
                        rows.append(base.ExactRow({s[e]:sign for e in subset},cap,"ordered_orbit_sum"))
    return replace(model,inequalities=(*model.inequalities,*rows))


def region_premises(inst,mask,box,group,ordered):
    images = [tuple(ordered[e] for e in p) for p in base.localization._graph_actions(7,mask)]
    outer = tuple((min(image[e][0] for image in images),max(image[e][1] for image in images))
                  for e in range(21))
    return (node_support(inst,mask,box,(),outer),
            sorted({tuple(sorted({p[e] for p in group})) for e in range(21)}))


def region_model(inst,mask,box,records,points):
    return frame_rank_model(ordered_model(inst,mask,box,(),records),points)


def contract_secondary_region(case, mask, key, perm, rounds):
    parts=key.split("_")
    base.require(parts[0]=="r" and all(p.isdecimal() for p in parts[1:]),"invalid secondary node key")
    directory = OUT/f"secondary_{mask}"
    inst = instance(case)
    group = base.localization._graph_actions(7,mask)
    raw = base.sdp.initial_box(inst,mask)
    stem="r"
    for number in parts[1:]:
        row=read_archive(directory/f"{stem}.gz")
        _,raw,group=next(item for item in secondary_children(raw,group,row["edges"],F(row["cut"]))
                         if item[0]==int(number))
        stem += "_"+number
    saved = read_archive(ARCHIVES/f"{mask}.ordered.json.gz")
    ordered = tuple((F(a),F(b)) for a,b in saved["box"])
    box,orbits = region_premises(inst,mask,raw,group,ordered)
    path=directory/f"region_{key}.gz"
    proof=dict(ordered_rounds=len(saved["history"]),perm=perm,history=[],empty=False)
    if path.exists():
        proof=read_archive(path)
        base.require(proof["ordered_rounds"]==len(saved["history"]) and proof["perm"]==perm,
                     "different conditional domain")
        if proof["empty"]:
            return
        box=tuple((F(a),F(b)) for a,b in proof["box"])
    points=tuple(tuple(map(F,case["witness"][i])) for i in perm)
    records=read_archive(ARCHIVES/"subclusters.json.gz")
    for i in range(len(proof["history"]),rounds):
        model=region_model(inst,mask,box,records,points)
        new=list(box)
        receipts=[]
        for orbit in orbits:
            for sign in (-1,1):
                result=base.sdp.solve(model,seconds=12,objective={model.variables["s"][orbit[0]]:sign})
                if result.certificate is None:
                    continue
                if result.certificate["farkas"]:
                    receipts.append([orbit[0],sign,result.certificate])
                    new=None
                    break
                old=new[orbit[0]]
                apply_contraction(new,orbit,sign,result.lower)
                if old!=new[orbit[0]]:
                    receipts.append([orbit[0],sign,result.certificate])
                if new[orbit[0]][0]>new[orbit[0]][1]:
                    new=None
                    break
            if new is None:
                break
        box=None if new is None else node_support(inst,mask,tuple(new),(),box)
        proof["history"].append(receipts)
        proof.update(empty=box is None,box=None if box is None else [[str(a),str(b)] for a,b in box])
        write_archive(path,proof,compression=3)
        print(f"region {key} round {i+1}, improvements={len(receipts)}, empty={box is None}",flush=True)
        if box is None or not receipts:
            break


def secondary_cover(case, mask, records, stages, budget, seconds):
    inst = instance(case)
    all_actions = base.localization._graph_actions(7,mask)
    directory = OUT / f"secondary_{mask}"
    directory.mkdir(exist_ok=True)
    context_path = directory / "context.gz"
    if context_path.exists():
        context = read_archive(context_path)
    else:
        ordered = ARCHIVES / f"{mask}.ordered.json.gz"
        data = read_archive(ordered if ordered.exists() else contraction_path(mask))
        key = "ordered_rounds" if ordered.exists() else "orbit_rounds"
        context = dict(mask=mask,box=data["box"],**{key:len(data["history"])})
        write_archive(context_path,context)
    box0 = base.sdp.initial_box(inst,mask)
    support = tuple((F(a),F(b)) for a,b in context["box"])
    later_round = None
    ordered_path = ARCHIVES/f"{mask}.ordered.json.gz"
    if "ordered_rounds" in context and ordered_path.exists():
        latest = read_archive(ordered_path)
        if len(latest["history"])>context["ordered_rounds"] and not latest["empty"]:
            later_round = len(latest["history"])
            support = tuple((F(a),F(b)) for a,b in latest["box"])
    transported = list(dict.fromkeys(tuple(support[e] for e in p) for p in all_actions))
    pending = deque([("r",box0,all_actions,0)])
    complete = {}
    unresolved = 0
    while pending:
        key,box,group,depth = pending.popleft()
        path = directory / f"{key}.gz"
        region = directory/f"region_{key}.gz"
        if region.exists() and (conditional:=read_archive(region))["empty"]:
            row = dict(region=conditional)
        elif path.exists():
            row = read_archive(path)
        elif budget <= 0:
            unresolved += 1
            continue
        else:
            row = None
            split = None
            if depth:
                model = secondary_model(inst,mask,box,group,transported,records)
                if model is None:
                    row = dict(empty=True)
                else:
                    result = base.sdp.solve(model,seconds=seconds)
                    if result.certificate and (result.certificate["farkas"] or result.lower > inst.U):
                        row = dict(proof=result.certificate)
                    if row is None and result.primal is not None and result.lower is not None and (
                            inst.U-F(1,4) < result.lower <= inst.U):
                        cuts = base.propose_morse_lift_rows(model,result.primal)
                        if cuts:
                            refined = base.with_morse_lift_rows(model,cuts)
                            trial = base.sdp.solve(refined,seconds=seconds)
                            if trial.certificate and (trial.certificate["farkas"] or trial.lower>inst.U):
                                row = dict(proof=trial.certificate,scalar_support=cuts)
                    if row is None:
                        split = base.branch.k_choose_split(model,result.primal)
            if row is None:
                if depth < len(stages):
                    chosen,cut = stages[depth]
                else:
                    e,cut = split
                    chosen = sorted({p[e] for p in group})
                    if len(chosen)>4 or any(not box[f][0]<cut<box[f][1] for f in chosen):
                        chosen = [e]
                row = dict(edges=chosen,cut=str(cut))
            elif later_round is not None:
                row["ordered_rounds"] = later_round
            write_archive(path,row,compression=3)
            budget -= 1
            print(f"secondary {mask} {key}: {next(iter(row))}",flush=True)
        complete[key] = row
        if "edges" in row:
            children = list(secondary_children(box,group,row["edges"],F(row["cut"])))
            pending.extend((f"{key}_{i}",b,g,depth+1) for i,b,g in children)
    if not unresolved:
        write_archive(ARCHIVES/f"{mask}.secondary.json.gz",dict(context=context,nodes=complete),compression=3)
    return unresolved


def resume_exclusion(case, mask, args, records):
    inst = instance(case)
    checkpoint = ARCHIVES / f"{mask}.state.gz"
    data = read_archive(checkpoint)
    state = base.SearchState.restore(data)
    base.require(state.instance == inst and state.mask == mask, "different exclusion checkpoint")
    outer = base.sdp.initial_box(inst, mask)
    rounds = 0
    if contraction_path(mask).exists():
        contraction = read_archive(contraction_path(mask))
        outer = tuple((F(a), F(b)) for a, b in contraction["box"])
        rounds = len(contraction["history"])
    ordered_path = ARCHIVES / f"{mask}.ordered.json.gz"
    ordered_rounds = None
    if ordered_path.is_file():
        ordered = read_archive(ordered_path)
        if ordered["empty"]:
            return
        base.require(state.order == base.SearchState.start(inst, mask).order, "ordered graph labels differ")
        ordered_rounds = len(ordered["history"])
        outer = tuple((F(a), F(b)) for a,b in ordered["box"])
        remaining = []
        for item in state.frontier:
            _, idx, raw, _, _ = item
            clipped = tuple((max(a,c), min(b,d)) for (a,b),(c,d) in zip(raw,outer,strict=True))
            if not base.branch._invalid_order(clipped,state.order):
                remaining.append(item)
                continue
            opts = dict(contracted_rounds=rounds, ordered_rounds=ordered_rounds, rank_cuts=[])
            row = dict(node=base.CertNode(idx,"order_infeasible").to_json(),model=opts)
            state.nodes[idx] = json.dumps(row,separators=(",",":"))
        if len(remaining) < len(state.frontier):
            print(f"graph {mask}: {len(state.frontier)-len(remaining)} boxes outside ordered support",flush=True)
            state.frontier = remaining
            heapq.heapify(state.frontier)
            data = state.checkpoint()
            data["node_encoding"] = "json"
            write_archive(checkpoint,data,compression=3)
    deadline = monotonic() + args.graph_seconds
    for _ in range(args.nodes):
        if not state.frontier or monotonic() >= deadline:
            break
        bound, idx, raw, inherited, _ = heapq.heappop(state.frontier)
        box = node_support(inst, mask, raw, state.order, outer)
        cuts = tuple(c for c in inherited if c["kind"] in ("trace", "frobenius"))
        opts = dict(contracted_rounds=rounds, rank_cuts=cuts, force_residuals=True)
        if ordered_rounds is not None:
            opts["ordered_rounds"] = ordered_rounds
        if box is None:
            record = {"node": base.CertNode(idx, "order_infeasible").to_json(), "model": opts}
        else:
            model = with_force_residuals(node_model(inst, mask, box, state.order, records, cuts))
            result = base.sdp.solve(model, seconds=args.seconds_per_node)
            record = base.branch._leaf(idx, result, opts, inst.U)
            if result.lower is not None:
                bound = max(bound, result.lower)
            if record is None:
                added = tuple(c for c in base.sdp.spectral_cuts(model, result.primal) if c not in cuts)
                if added:
                    cuts = (*cuts, *added)
                    opts["rank_cuts"] = cuts
                    model = with_force_residuals(node_model(inst, mask, box, state.order, records, cuts))
                    result = base.sdp.solve(model, seconds=args.seconds_per_node)
                    record = base.branch._leaf(idx, result, opts, inst.U)
                    if result.lower is not None:
                        bound = max(bound, result.lower)
            if record is None:
                edge, cut = base.branch.k_choose_split(model, result.primal) or base.localization._split(box)
                ids = (state.next_id, state.next_id + 1)
                state.next_id += 2
                record = {"node": base.CertNode(idx, "split", ids, edge, cut).to_json()}
                for child, subbox in zip(ids, base.branch._children(raw, edge, cut), strict=True):
                    heapq.heappush(state.frontier, (bound, child, subbox, cuts, None))
        state.nodes[idx] = json.dumps(record, separators=(",", ":"))
        data = state.checkpoint()
        data["node_encoding"] = "json"
        write_archive(checkpoint, data, compression=3)
    print(f"graph {mask}: {len(state.nodes)} processed, {len(state.frontier)} open", flush=True)
    if state.frontier:
        raise RuntimeError(f"graph {mask} has {len(state.frontier)} open boxes")
    write_archive(ARCHIVES / f"{mask}.contracted.json.gz", data)


def candidate_root(case):
    root = base.candidate_root(instance(case), case["weak_mask"])
    q = base.localization._exact_q(base.localization._coordinates(case["witness"]))
    priority = sorted(range(21), key=q.__getitem__, reverse=True)
    return replace(root, order=base.priority_order(7, root.weak_mask, priority))


def restricted_candidate_objective(objective, outer, fragments):
    parent, terms, offset = objective
    clipped = tuple((max(a,c), min(b,d)) for (a,b),(c,d) in zip(parent.box, outer, strict=True))
    if any(a>b for a,b in clipped):
        return None
    box = base.exclusion_support(parent.instance, parent.weak_mask, clipped, parent.order,
                                 rank=True, prior=LOWER, radon=True)
    if box is None:
        return None
    model = fragment_rows(base.force_model(parent.instance, parent.weak_mask, box, parent.order,
                                            (), LOWER, True), fragments)
    ceiling = base.ExactRow(base.sdp.energy_objective(model), parent.instance.U, "sublevel_energy")
    model = replace(model, inequalities=(*model.inequalities, ceiling))
    ref = tuple(F(terms[j])/2 if j in terms else F(0) for j in parent.variables["s"])
    smaller = base.sdp.distance_model(model, ref)
    base.require(smaller[1:] == (terms, offset), "objective changed on restricted support")
    return smaller


def polished_objective(kind, objective, outer, fragments, ref, frame=False):
    parent, terms, offset = objective
    box = node_support(parent.instance, parent.weak_mask, parent.box, parent.order, outer)
    if box is None:
        return None
    model = with_force_residuals(node_model(parent.instance, parent.weak_mask, box, parent.order, fragments, ()))
    if frame:
        model = frame_rank_model(model, ref.points)
    ceiling = base.ExactRow(base.sdp.energy_objective(model), parent.instance.U, "sublevel_energy")
    model = replace(model, inequalities=(*model.inequalities, ceiling))
    if kind == "distance":
        reduced = base.sdp.distance_model(model, ref.distances)
    elif kind == "gram":
        reduced = base.sdp.gram_model(model, ref.points)
    else:
        raise ValueError("unknown polishing objective")
    base.require(reduced[1:] == (terms, offset), "objective changed under contraction")
    return reduced


def polish_candidate(case, args, saved, fragments):
    root = candidate_root(case)
    ball = read_archive(BALL)
    loc = base.localization
    _, refs, local = loc._root_references(root, ball, POT)
    base.require(len(refs) == 1, "polish requires a single ordered reference")
    outer = tuple((F(a), F(b)) for a, b in saved["box"])
    d_max, gram = F(ball["D_max"]), loc._gram_cutoff(ball)
    checkpoint = ARCHIVES / "candidate.state.gz"
    state = read_archive(checkpoint)
    expected = dict(instance=base.branch._instance_json(root.instance), mask=root.weak_mask,
                    order=[list(pair) for pair in root.order],
                    support=[[str(lo), str(hi)] for lo, hi in root.box], rigidity=ball)
    base.require(state["context"] == expected and state["receipt_encoding"] == "json",
                 "candidate checkpoint premises differ")
    pending = state["frontier"]
    deadline = monotonic() + args.graph_seconds
    for _ in range(args.nodes):
        if not pending or monotonic() >= deadline:
            break
        idx, raw = pending.pop(0)
        box = loc._clip_order(tuple((F(a), F(b)) for a, b in raw), root.order)
        analytic = loc._analytic_leaf(root, box, POT, refs, local, d_max)
        receipt, split = None, None
        if analytic is not None:
            receipt = dict(closure=analytic[0], representative=analytic[1])
        else:
            restricted = node_support(root.instance, root.weak_mask, box, root.order, outer)
            bound = None if restricted is None else -loc._box_distance_upper(restricted, refs[0].distances)
            closure = loc._objective_leaf("distance", bound, root.instance.U, d_max, gram)
            if closure is not None:
                receipt = dict(closure=closure, representative=0, objective="distance",
                               lower=None if bound is None else str(bound),
                               proof=dict(box_rounds=len(saved["history"])))
            for kind in (() if receipt else ("distance", "gram")):
                obj = loc._objective(root, box, refs, kind, 0, base.localization_model, base.sdp)
                reduced = polished_objective(kind, obj, outer, fragments, refs[0], frame=True)
                dual = bound = None
                if reduced is not None:
                    model, terms, const = reduced
                    seconds = args.seconds_per_node if kind == "distance" else 25
                    result = base.sdp.solve(model, objective=terms, constant=const, seconds=seconds)
                    if result.primal is not None and split is None:
                        split = base.branch.k_choose_split(model, result.primal)
                    dual = result.certificate
                    if dual is None:
                        continue
                    if not dual["farkas"]:
                        bound = result.lower
                closure = loc._objective_leaf(kind, bound, root.instance.U, d_max, gram)
                if closure is not None:
                    receipt = dict(closure=closure, representative=0, objective=kind,
                                   lower=None if bound is None else str(bound),
                                   proof=dict(polished_rounds=len(saved["history"]), dual=dual, frame=True))
                    break
        if receipt is None:
            edge, cut = split or loc._split(box)
            left = state["next_id"]
            node = base.CertNode(idx, "split", (left, left+1), edge, cut)
            state["next_id"] += 2
            for child, subbox in zip(node.children, loc._child_boxes(box, edge, cut), strict=True):
                pending.append([child, [[str(a), str(b)] for a, b in subbox]])
        else:
            types = {"excluded_energy": "dual", "excluded_distance": "dual", "excluded_farkas": "farkas",
                     "order_infeasible": "order_infeasible"}
            node = base.CertNode(idx, types.get(receipt["closure"], "localized"), certificate=str(idx))
            state["receipts"][str(idx)] = json.dumps(receipt, separators=(",", ":"))
        state["nodes"].append(node.to_json())
        write_archive(checkpoint, state, compression=3)
        print(f"candidate {idx}: {node.kind}, {len(pending)} open", flush=True)
    if pending:
        raise RuntimeError(f"candidate has {len(pending)} open boxes")
    tree = dict(archive=base.CertArchiveSpec("localization", 0, len(state["nodes"])).to_json(),
                rigidity=ball, reference_orbits_ordered=1, ordered_representatives=[list(refs[0].action)],
                nodes=state["nodes"], receipts=base.PackedReceipts(state["receipts"]),
                base_case=dict(case, candidate_order=[list(p) for p in root.order]))
    base.atomic_archive(CAND, lambda out: loc.write_localization_tree(tree, out))


def contracted_candidate(case, args, saved, fragments):
    root = candidate_root(case)
    ball = read_archive(BALL)
    outer = tuple((F(a),F(b)) for a,b in saved["box"])
    rounds = len(saved["history"])
    split = None
    last_result = None

    def propose(kind, objective):
        nonlocal split, last_result
        base.require(kind == "distance", "unexpected candidate objective")
        reduced = restricted_candidate_objective(objective, outer, fragments)
        split, dual, last_result = None, None, None
        if reduced is not None:
            m, terms, const = reduced
            result = base.sdp.solve(m, objective=terms, constant=const, seconds=args.seconds_per_node)
            dual = result.certificate
            if result.primal is not None:
                split = base.branch.k_choose_split(m, result.primal)
            if dual is None:
                return None
            if not dual["farkas"]:
                last_result = result.lower
        return dict(orbit_contraction=rounds, dual=dual)

    tree = base.continue_localization(root, POT, ball, propose, lambda *_: last_result,
                                      ARCHIVES / "candidate.state.gz", args.nodes, lambda: split)
    tree["base_case"] = dict(case, candidate_order=[list(p) for p in root.order])
    base.atomic_archive(CAND, lambda out: base.localization.write_localization_tree(tree, out))


def search(case, args, mask):
    inst = instance(case)
    try:
        if mask == case["weak_mask"]:
            if CAND.exists():
                return f"completed {mask}"
            if args.contraction_rounds:
                contract_case(case, mask, read_archive(ARCHIVES / "subclusters.json.gz"),
                              args.contraction_rounds, refine=True)
            checkpoint = ARCHIVES / "candidate.state.gz"
            if checkpoint.is_file() and contraction_path(mask).is_file():
                polish_candidate(case, args, read_archive(contraction_path(mask)),
                                 read_archive(ARCHIVES / "subclusters.json.gz"))
                return f"completed {mask} from checkpoint"
            if checkpoint.is_file():
                args = copy(args)
                args.nodes += read_archive(checkpoint)["next_id"] - 1
            if contraction_path(mask).is_file():
                contracted_candidate(case, args, read_archive(contraction_path(mask)),
                                     read_archive(ARCHIVES / "subclusters.json.gz"))
            else:
                base.localize(inst, POT, ARCHIVES, case, args)
        else:
            if exclusion_complete(mask):
                return f"completed {mask}"
            table = ARCHIVES / "subclusters.json.gz"
            if table.is_file() and (ARCHIVES / f"{mask}.state.gz").is_file():
                records = read_archive(table)
                if getattr(args, "ordered_rounds", 0):
                    if not contraction_path(mask).exists():
                        contract_case(case, mask, records, 1)
                    ordered_contraction(case, mask, records, range(21), args.ordered_rounds)
                    if exclusion_complete(mask):
                        return f"completed {mask} by ordered contraction"
                resume_exclusion(case, mask, args, records)
                return f"completed {mask} from checkpoint"
            if table.is_file() and strengthened_root(case, mask, read_archive(table)):
                return f"completed {mask} using induced fragments"
            base.exclude(inst, mask, ARCHIVES, args, LOWER)
    except RuntimeError as error:
        if "open" not in str(error):
            raise
        return str(error)
    return f"completed {mask}"


def exclusion_complete(mask):
    paths = (*base.exclusion_paths(ARCHIVES, mask), ARCHIVES / f"{mask}.fragment.json.gz",
             ARCHIVES / f"{mask}.contracted.json.gz",ARCHIVES / f"{mask}.secondary.json.gz",
             ARCHIVES / f"{mask}.symmetric.json.gz")
    if any(path.is_file() for path in paths):
        return True
    ordered = ARCHIVES / f"{mask}.ordered.json.gz"
    return ordered.is_file() and read_archive(ordered)["empty"] is True


def secondary_stages(mask):
    if mask == 7:
        cross = next(o for o in edge_orbits(mask) if len(o)==9)
        ring = [base.census.edges(7).index(e) for e in ((1,2),(1,3),(2,3))]
        return [(list(cross),F(7,5)),(ring,F(13,10))]
    if mask == 202:
        return [([13,14,15],F(3,2)),([4,5,9,10],F(9,8))]
    if mask == 2320:
        cross = next(o for o in edge_orbits(mask) if len(o)==12)
        return [(list(cross),F(7,5))]
    if mask in (69,76):
        endpoints,others = ((2,3),(4,5,6)) if mask==69 else ((3,4),(1,2))
        pairs = base.census.edges(7)
        cross = [pairs.index(tuple(sorted((i,j)))) for i in endpoints for j in others]
        return [(cross,F(3,2))]
    raise ValueError("no secondary partition selected for this graph")


def resume_secondary(case,mask,records,budget,seconds,region,rounds):
    if region is not None:
        base.require(rounds>0,"conditional search requires a positive round count")
        pairs=base.census.edges(7)
        index={p:i for i,p in enumerate(pairs)}
        def mismatch(p):
            image=sum(1<<e for e,(i,j) in enumerate(pairs)
                      if case["weak_mask"]>>index[tuple(sorted((p[i],p[j])))]&1)
            return (image^mask).bit_count()
        perm=list(min(permutations(range(7)),key=mismatch))
        contract_secondary_region(case,mask,region,perm,rounds)
    return secondary_cover(case,mask,records,secondary_stages(mask),budget,seconds)


# A monomial of degree at most six stores the exponent of each edge in
# three bits. Products of two cubics therefore use ordinary integer addition.
def moment_code(edges):
    return sum(1 << (3*e) for e in edges)


@lru_cache(maxsize=1)
def moment_orbits(mask=0, degree_limit=6):
    group = base.localization._graph_actions(7,mask)
    images = [tuple(1 << (3*e) for e in p) for p in group]
    ids, reps = {}, []
    for degree in range(degree_limit+1):
        for a in combinations_with_replacement(range(21),degree):
            if moment_code(a) in ids:
                continue
            idx = len(reps)
            reps.append(a)
            for p in images:
                ids[sum(p[e] for e in a)] = idx
    return ids,reps


def moment_support(inst):
    lo,hi = base.sdp.initial_box(inst,0)[0]
    return F((lo*4096).__floor__(),4096), F((hi*4096).__ceil__(),4096)


def polynomial_product(left,right):
    out = defaultdict(int)
    for a,b in left.items():
        for c,d in right.items():
            out[a+c] += b*d
    return {k:v for k,v in out.items() if v}


def moment_box_product(positive,negative):
    poly = {moment_code(positive):1}
    for e in negative:
        poly = polynomial_product(poly,{0:1,1<<(3*e):-1})
    return poly


@lru_cache(maxsize=3)
def gram_minor(lo,hi,cols):
    # 4096 times the squared distance has integer coefficients. The
    # doubled anchor Gram has entries q_0i + q_0j - q_ij and rank <= 3.
    pairs = base.census.edges(7)
    def gram(i,j):
        terms = defaultdict(int)
        for a,b,sign in ((0,i,1),(0,j,1),(i,j,-1)):
            if a != b:
                terms[0] += sign*int(lo*4096)
                terms[1<<(3*pairs.index(tuple(sorted((a,b)))))] += sign*int((hi-lo)*4096)
        return dict(terms)
    terms = defaultdict(int)
    for p in permutations(range(4)):
        sign = (-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
        poly = {0:sign}
        for i,j in enumerate(p):
            poly = polynomial_product(poly,gram(i+1,cols[j]))
        for k,v in poly.items():
            terms[k]+=v
    return {k:v for k,v in terms.items() if v}


def young_squares(ids, mons=None, classes=None, n_moments=None, involution=None):
    """Propose polynomial bases by row symmetrization and column alternation."""
    import numpy as np
    pairs = base.census.edges(7)
    if mons is None:
        mons = [a for k in range(4) for a in combinations_with_replacement(range(21),k)]
    if classes is None:
        classes = [tuple(range(7))]
    if n_moments is None:
        n_moments = len(moment_orbits()[1])
    codes = [moment_code(a) for a in mons]
    index = {a:i for i,a in enumerate(mons)}
    multiplic = np.array([[ids[a+b] for b in codes] for a in codes],dtype=np.int32)
    @lru_cache(maxsize=5040)
    def action(p):
        edges = [pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
        return np.array([index[tuple(sorted(edges[e] for e in a))] for a in mons],dtype=np.int16)
    for vectors,norms in young_vectors(len(mons),classes,action,involution):
        basis = [[[codes[i],int(a)] for i,a in zip(inds,coeff)] for inds,coeff in vectors]
        coefficients = []
        for i,(I,a) in enumerate(vectors):
            for j,(J,b) in enumerate(vectors[:i+1]):
                counts = np.bincount(multiplic[np.ix_(I,J)].ravel(),weights=np.outer(a,b).ravel(),
                                     minlength=n_moments)
                coefficients.append(-counts*(1 if i==j else np.sqrt(2))/(norms[i]*norms[j]))
        yield basis,norms,np.stack(coefficients)


def young_vectors(size,classes,action,involution=None):
    import numpy as np
    from scipy.linalg import qr
    def subgroup(groups):
        for images in product(*(permutations(g) for g in groups)):
            p = list(range(7))
            odd = 0
            for g,image in zip(groups,images):
                odd += sum(i>j for i,j in combinations(image,2))
                for i,j in zip(g,image):
                    p[i]=j
            yield action(tuple(p)),(-1)**odd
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
        row_actions = np.stack([p for p,_ in subgroup(rows)])
        column_actions,signs = zip(*subgroup(cols))
        column_actions = np.stack(column_actions)
        signs = np.asarray(signs)
        seen = np.zeros(size,bool)
        vectors = []
        for i in range(size):
            if seen[i]:
                continue
            orbit = np.unique(row_actions[:,i])
            seen[orbit]=True
            coefficients = np.bincount(column_actions[:,orbit].ravel(),
                weights=np.broadcast_to(signs[:,None],(len(signs),len(orbit))).ravel(),minlength=size)
            if coefficients.any():
                vectors.append(coefficients)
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


def construct_moment_exclusion(case):
    import clarabel
    import numpy as np
    from scipy.sparse import csc_matrix,csr_matrix,eye,hstack,vstack
    inst = instance(case)
    ids,reps = moment_orbits()
    ny = len(reps)
    grid = np.linspace(0,1,129)
    n = ny+len(grid)
    lo,hi = moment_support(inst)
    def vector(poly,offset=0):
        v = np.zeros(n)
        for k,c in poly.items():
            v[ids[k+offset]] += c
        return v
    boxes,ranks,A,E,seen = [],[],[],[],set()
    for a in reps:
        for bits in range(1<<len(a)):
            pos = tuple(e for i,e in enumerate(a) if bits>>i&1)
            neg = tuple(e for i,e in enumerate(a) if not bits>>i&1)
            v = -vector(moment_box_product(pos,neg))
            mark = v[:ny].astype(np.int16).tobytes()
            if mark not in seen:
                seen.add(mark)
                A.append(csr_matrix(v))
                boxes.append((pos,neg))
    seen.clear()
    for cols in ((1,2,3,4),(1,2,3,5),(1,2,5,6)):
        poly = gram_minor(lo,hi,cols)
        for degree in range(3):
            for x in combinations_with_replacement(range(21),degree):
                v = vector(poly,moment_code(x))/4096.**4
                norm = np.linalg.norm(v)
                if norm<1.e-8:
                    continue
                v /= norm
                mark = v[:ny].round(8).tobytes()
                if mark not in seen:
                    seen.add(mark)
                    ranks.append((cols,x,norm))
                    E.append(csr_matrix(v))
    v = vector({0:1})
    E.append(csr_matrix(v))
    for k in range(7):
        v = vector({k:1})  # Edge zero occupies the low three bits.
        v[ny:] = -grid**k
        E.append(csr_matrix(v))
    rad = np.sqrt(float(lo)+float(hi-lo)*grid)
    u = np.exp(3*(1-rad))
    v = np.zeros(n)
    v[ny:] = rad*u*(u-1)
    E.append(csr_matrix(v))
    rhs = np.zeros(len(E))
    rhs[len(ranks)]=1
    mats = [vstack(E),vstack(A),eye(n),-eye(n)]
    right = [rhs,np.zeros(len(A)),np.ones(n),np.zeros(n)]
    cones = [clarabel.ZeroConeT(len(E)),clarabel.NonnegativeConeT(len(A)+2*n)]
    blocks = []
    for basis,norms,C in young_squares(ids):
        mats.append(hstack([csr_matrix(C),csr_matrix((len(C),n-ny))]))
        right.append(np.zeros(len(C)))
        cones.append(clarabel.PSDTriangleConeT(len(basis)))
        blocks.append((basis,norms))
    obj = np.zeros(n)
    obj[ny:] = 21*(u*u-2*u)
    settings = clarabel.DefaultSettings()
    settings.verbose=False
    settings.max_threads=1
    settings.time_limit=120
    result = clarabel.DefaultSolver(csc_matrix((n,n)),obj,vstack(mats,format="csc"),
                                     np.concatenate(right),cones,settings).solve()
    print(f"symmetric moment proposal {result.status}: {result.obj_val_dual}",flush=True)
    base.require(result.obj_val_dual is not None and result.obj_val_dual>float(inst.U),"open moment relaxation")
    z = result.z
    scale = 1<<44
    record = dict(scale=scale,box=[],rank=[],squares=[],marginal=[round(t*scale) for t in
                  z[len(ranks)+1:len(E)-1]],virial=round(z[len(E)-1]*scale))
    for (cols,x,norm),v in zip(ranks,z):
        k=round(v/norm*scale)
        if k:
            record["rank"].append([cols,x,k])
    for (pos,neg),v in zip(boxes,z[len(E):]):
        k=round(max(v,0)*scale)
        if k:
            record["box"].append([pos,neg,k])
    idx=len(E)+len(A)+2*n
    for basis,norms in blocks:
        size=len(basis)
        Z=np.zeros((size,size))
        for i in range(size):
            for j in range(i+1):
                Z[i,j]=Z[j,i]=z[idx]/(1 if i==j else np.sqrt(2))
                idx+=1
        vals,vec=np.linalg.eigh(Z)
        factors = [[round(float(v)*scale) for v in (np.sqrt(value)*direction/norms)]
                   for value,direction in zip(vals,vec.T) if value>0]
        record["squares"].append(dict(basis=basis,factors=factors))
    base.require(idx==len(z),"unread moment dual")
    lower = moment_exclusion_floor(inst,record)
    base.require(lower>inst.U,"open exact moment bound")
    record["floor"]=str(lower)
    write_archive(ARCHIVES/"0.symmetric.json.gz",record,compression=3)
    print(f"exact symmetric moment floor {float(lower):.10f}",flush=True)


def moment_exclusion_floor(inst,record):
    """Evaluate the degree-six certificate on a uniformly relabeled seven-point cloud.

    Each orbit moment is the expectation of a normalized distance monomial.
    Subtracting box products and polynomial squares preserves a lower bound.
    Every four-by-four anchor Gram minor vanishes in three dimensions. The
    remaining energy bound splits into a scalar Morse marginal and a linear
    combination of moments in [0,1], with the constant moment fixed at one.
    The scalar virial multiplier has zero expectation at stationarity.
    """
    base.require((inst.d,inst.n,inst.rho,inst.is_stationary)==(3,7,3,True),"wrong moment geometry")
    ids,reps = moment_orbits()
    lo,hi = moment_support(inst)
    scale = record["scale"]
    base.require(type(scale) is int and scale>0 and len(record["marginal"])==7,"invalid moment scale")
    denom = scale**2*4096**4
    residual = [0]*len(reps)
    def edges(seq,maximum):
        base.require(len(seq)<=maximum and all(type(e) is int and 0<=e<21 for e in seq),"invalid edge monomial")
    for pos,neg,weight in record["box"]:
        edges([*pos,*neg],6)
        base.require(type(weight) is int and weight>=0,"negative box multiplier")
        for m,v in moment_box_product(pos,neg).items():
            residual[ids[m]] -= v*weight*(denom//scale)
    for cols,x,weight in record["rank"]:
        edges(x,2)
        base.require(len(cols)==4 and len(set(cols))==4 and all(type(c) is int and 1<=c<=6 for c in cols)
                     and type(weight) is int,"invalid Gram minor")
        code=moment_code(x)
        for m,v in gram_minor(lo,hi,tuple(cols)).items():
            residual[ids[code+m]] += v*weight*scale
    cubic = {moment_code(a) for k in range(4) for a in combinations_with_replacement(range(21),k)}
    for block in record["squares"]:
        basis,factors=block["basis"],block["factors"]
        base.require(all(type(m) is int and m in cubic and type(v) is int for p in basis for m,v in p)
                     and all(len(f)==len(basis) and all(type(v) is int for v in f) for f in factors),
                     "invalid polynomial square")
        for i,p in enumerate(basis):
            for j,s in enumerate(basis[:i+1]):
                weight=sum(f[i]*f[j] for f in factors)*(1+(i!=j))*4096**4
                if weight:
                    for m,v in p:
                        mult = weight*v
                        for k,t in s:
                            residual[ids[m+k]] -= mult*t
    values=record["marginal"]
    base.require(all(type(v) is int for v in [*values,record["virial"]]),"invalid marginal polynomial")
    for k,v in enumerate(values):
        residual[ids[k]]+=v*(denom//scale)
    floor=F(residual[0]+sum(min(0,c) for c in residual[1:]),denom)
    # y_0=1, and all other symmetrized monomials in the normalized
    # squared distances lie in [0,1]. The same marginal applies to all
    # 21 pairs under relabeling; its expected virial is exactly zero.
    return floor + marginal_floor(lo,hi,[F(v,scale) for v in values],21,F(record["virial"],scale))


def marginal_floor(lo,hi,polynomial,multiplicity,virial):
    I=base.Interval
    def eval_poly(c,x):
        out=I.rational(0)
        for v in reversed(c):
            out=out*x+v
        return out
    def point(x):
        q=I.rational(lo+(hi-lo)*x)
        return (multiplicity*POT.energy_interval(q)+virial*POT.virial_interval(q)-eval_poly(polynomial,I.rational(x))).bounds()[0]
    slices=1024
    previous=point(0)
    minimum=None
    second=[k*(k-1)*v for k,v in enumerate(polynomial) if k>=2]
    for j in range(slices):
        a,b=F(j,slices),F(j+1,slices)
        current=point(b)
        x=I.rational(a,b)
        q=lo+(hi-lo)*x
        rad=q.sqrt()
        u=POT.u_interval(q)
        w=u.square()
        # For tau(r)=r*(w-u), tau''(q)=(h''/r+h'/r^2-h/r^3)/4.
        tau2=(9*(4*w-u)*rad.reciprocal()+3*(u-2*w)*rad.inverse_power(2)
              -(w-u)*rad.inverse_power(3))/4
        curvature=(hi-lo)**2*(multiplicity*POT.radial_hessian_intervals(q)[-1]/4+virial*tau2)-eval_poly(second,x)
        bound=min(previous,current)-max(F(0),curvature.bounds()[1])/(8*slices*slices)
        minimum=bound if minimum is None else min(minimum,bound)
        previous=current
    return minimum


def colored_support(support):
    # Round outwards so all anchor Gram coefficients have the same denominator.
    return tuple((F((a*4096).__floor__(),4096), F((b*4096).__ceil__(),4096))
                 for a,b in support)


@lru_cache(maxsize=1024)
def colored_minor(box, rows, cols):
    pairs = base.census.edges(7)
    entries = {}
    for i in rows:
        for j in cols:
            terms = defaultdict(int)
            for a,b,sign in ((0,i,1),(0,j,1),(i,j,-1)):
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
    pairs = base.census.edges(7)
    def twins(i,j):
        return all((mask>>pairs.index(tuple(sorted((i,k)))) ^
                    mask>>pairs.index(tuple(sorted((j,k))))) & 1 == 0
                   for k in range(7) if k not in (i,j))
    return sorted({tuple(j for j in range(7) if j==i or twins(i,j)) for i in range(7)})


@lru_cache(maxsize=8192)
def harmonic_kernel(box,kind,i,j):
    """Integer-scaled Gram entries of centered positions or real spherical harmonics."""
    pairs=base.census.edges(7)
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
        pieces=[(-49,distance(i,j))]
        pieces.extend((7,distance(i,k)) for k in range(7))
        pieces.extend((7,distance(j,k)) for k in range(7))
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


def harmonic_scaling(kind):
    return {"center":98*4096,"tensor":4*4096**2,"harmonic4":16*4096**4}[kind]


def harmonic_offset(edge):
    return 0 if edge<0 else (1+edge//21)*moment_code([edge%21])


@lru_cache(maxsize=16)
def singleton_involution(mask):
    classes=colored_classes(mask)
    fixed={i for g in classes if len(g)>1 for i in g}
    pairs=base.census.edges(7)
    for p in permutations(range(7)):
        if all(i==j for i,j in enumerate(p)) or any(p[i]!=i for i in fixed):
            continue
        if all(p[p[i]]==i for i in range(7)) and all(
                (mask>>e&1)==(mask>>pairs.index(tuple(sorted((p[i],p[j]))))&1)
                for e,(i,j) in enumerate(pairs)):
            return p
    return None


def principal_blocks(basis,norms,C,cap):
    # Every principal Gram submatrix remains positive semidefinite.
    # The replay checks its squared polynomials in the original basis.
    if len(basis)<=cap:
        yield basis,norms,C
        return
    chunks=[list(range(i,min(i+cap,len(basis)))) for i in range(0,len(basis),cap)]
    for group in chunks:
        triangular=[i*(i+1)//2+j for pos,i in enumerate(group) for j in group[:pos+1]]
        yield [basis[i] for i in group],norms[group],C[triangular]


def harmonic_squares(mask,box,kind,basis_ids,ny,extended):
    import numpy as np
    from scipy.sparse import csr_matrix
    vertex=kind=="center"
    slots=range(7 if vertex else 21)
    labels=[(i,e) for i in slots for e in ([-1] if kind=="harmonic4" else range(-1,42 if extended else 21))]
    index={x:i for i,x in enumerate(labels)}
    pairs=base.census.edges(7)
    @lru_cache(None)
    def action(p):
        edges=[pairs.index(tuple(sorted((p[a],p[b])))) for a,b in pairs]
        return np.asarray([index[p[i] if vertex else edges[i],-1 if e<0 else 21*(e//21)+edges[e%21]]
                           for i,e in labels],dtype=np.int16)
    group=np.stack([action(p) for p in permutations(range(7))
                    if all((mask>>e&1)==(mask>>pairs.index(tuple(sorted((p[i],p[j]))))&1)
                           for e,(i,j) in enumerate(pairs))])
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
            I,J=group[:,i],group[:,j]
            orbs[I,J]=orbs[J,I]=count
            count+=1
    matrix=csr_matrix((values,(rr,cc)),shape=(count,ny))
    for vectors,norms in young_vectors(size,colored_classes(mask),action,singleton_involution(mask)):
        basis=[[[list(labels[i]),int(a)] for i,a in zip(inds,coeff)] for inds,coeff in vectors]
        cs=[]
        for i,(I,a) in enumerate(vectors):
            for j,(J,b) in enumerate(vectors[:i+1]):
                h=np.bincount(orbs[np.ix_(I,J)].ravel(),weights=np.outer(a,b).ravel(),minlength=count)
                cs.append(-(h@matrix)*(1 if i==j else np.sqrt(2))/(norms[i]*norms[j]))
        yield basis,norms,np.stack(cs)


def polyval(coeffs,x):
    y=0
    for c in reversed(coeffs):
        y=y*x+c
    return y


@lru_cache(maxsize=256)
def gamma_approx_error(lo,hi,coeffs):
    # Midpoint mean-value enclosure of gamma(q(x))-p(x) on each slice.
    deriv=[i*c for i,c in enumerate(coeffs) if i]
    err=F(0)
    count=256
    for i in range(count):
        x=base.Interval.rational(F(i,count),F(i+1,count))
        mid=F(2*i+1,2*count)
        q=lo+(hi-lo)*x
        r=q.sqrt()
        u=POT.u_interval(q)
        d=(3*(u-2*u.square())/q-(u.square()-u)*r.inverse_power(3))/2
        slope=((hi-lo)*d-polyval(deriv,x)).bounds()
        center=(POT.gamma_interval(base.Interval.rational(lo+(hi-lo)*mid))-polyval(coeffs,mid)).bounds()
        err=max(err,max(map(abs,center))+max(map(abs,slope))/(2*count))
    return F((err*2**24).__ceil__(),2**24)


def approximate_force(box,i,k,profiles):
    """Twice the projected nodal force, with a uniform absolute remainder."""
    pairs=base.census.edges(7)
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
    for j in range(7):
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


def force_product_row(poly,error,sign,e,negative):
    terms={m:sign*v for m,v in poly.items()}
    terms[0]=terms.get(0,0)-error
    if e<0:
        return terms
    code=moment_code([e])
    return polynomial_product(terms,{0:1,code:-1} if negative else {code:1})


@lru_cache(maxsize=16)
def colored_subsets(mask):
    orbits=edge_orbits(mask)
    pairs=base.census.edges(7)
    out={}
    for n in (5,6):
        for keep in combinations(range(7),n):
            edges={pairs.index(p) for p in combinations(keep,2)}
            counts=tuple(len(edges.intersection(o)) for o in orbits)
            simple= -len(edges)+(1-TAU)*sum(mask>>e&1 for e in edges)
            out[counts]=max(LOWER[n],simple)
    return tuple(sorted(out.items()))


def dsdp_moments(mat,right,obj,eq,end,blocks):
    """Propose a full matrix dual using a Schur complement on the moment variables."""
    import numpy as np
    from cvxopt import matrix,spmatrix,dsdp
    from scipy.sparse import vstack
    def sparse(a):
        a=a.tocoo()
        return spmatrix(a.data,a.row.astype(int),a.col.astype(int),size=a.shape)
    G=sparse(vstack((mat[:eq],-mat[:eq],mat[eq:end])))
    # The two one-sided proposal rows have a small interior. The exact replay
    # uses their multiplier difference on the original polynomial equality.
    h=matrix(np.r_[right[:eq]+1.e-8,-right[:eq]+1.e-8,right[eq:end]])
    matrices=[]
    zeros=[]
    pos=end
    for basis,_ in blocks:
        size=len(basis)
        i,j=np.tril_indices(size)
        a=mat[pos:pos+len(i)].tocoo()
        scale=np.where(i==j,1.,np.sqrt(2.))
        matrices.append(spmatrix(a.data/scale[a.row],(i+size*j)[a.row],a.col.astype(int),size=(size**2,len(obj))))
        zeros.append(matrix(0.,(size,size)))
        pos+=len(i)
    options={"DSDP_GapTolerance":1.e-8,"DSDP_MaxIts":150,"DSDP_Monitor":5}
    status,_,_,linear,psd=dsdp.sdp(matrix(obj),G,h,matrices,zeros,1.e5,2.,options=options)
    weights=np.array(linear).reshape(-1)
    z=np.empty(len(right))
    z[:eq]=weights[:eq]-weights[eq:2*eq]
    z[eq:end]=weights[2*eq:]
    pos=end
    for (basis,_),Z in zip(blocks,psd):
        i,j=np.tril_indices(len(basis))
        z[pos:pos+len(i)]=np.array(Z)[i,j]*np.where(i==j,1.,np.sqrt(2.))
        pos+=len(i)
    return status,float(-right@z),z


def construct_colored_moment(case,mask,support,*,extended=False,backend="clarabel"):
    import clarabel
    import numpy as np
    from scipy.linalg import qr
    from scipy.sparse import csr_matrix,csc_matrix,eye,hstack,vstack
    inst=instance(case)
    orbits=edge_orbits(mask)
    box=colored_support(support)
    ids,reps=moment_orbits(mask,6 if extended else 4)
    mons=[a for k in range(3) for a in combinations_with_replacement(range(21),k)]
    if extended:
        mons += [a for a in combinations_with_replacement(range(21),3) if len(set(a))<=2]
    active=sorted({ids[moment_code(a)+moment_code(b)] for i,a in enumerate(mons) for b in mons[:i+1]})
    columns={k:i for i,k in enumerate(active)}
    ny=len(active)
    basis_ids={k:columns[i] for k,i in ids.items() if i in columns}
    grid=np.linspace(0,1,65)
    n=ny+len(grid)*len(orbits)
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
    if extended:
        for degree_force in (4,5):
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
            group=[p for p in permutations(range(7)) if all(p[i] in g for g in classes for i in g)]
            for i in range(7):
                for k in range(7):
                    if i==k or (i,k)!=min((p[i],p[k]) for p in group):
                        continue
                    poly,error=approximate_force(box,i,k,profile)
                    for e in range(-1,21 if degree_force==4 else 0):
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
    # The 6x6 Gram of the six differences from vertex zero has rank at most three.
    # Rank equations can be multiplied by arbitrary distance monomials.
    seen.clear()
    representatives=list(combinations(range(1,7),4))
    for i,rows in enumerate(representatives):
        for cols in representatives[:i+1]:
            poly=colored_minor(box,rows,cols)
            offsets=[()]
            if extended:
                offsets.extend((e,) for e in range(21))
                offsets.extend((e,e) for e in range(21))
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
        segment=slice(ny+len(grid)*index,ny+len(grid)*(index+1))
        for k in range(degree+1):
            row=np.zeros(n)
            row[basis_ids[k*moment_code([e])]]=1
            row[segment]=-grid**k
            E.append(csr_matrix(row))
        rad=np.sqrt(float(lo)+float(hi-lo)*grid)
        u=np.exp(3*(1-rad))
        obj[segment]=len(orbit)*(u*u-2*u)
        vir[segment]=len(orbit)*rad*u*(u-1)
    subsets=colored_subsets(mask)
    for counts,floor in subsets:
        row=np.zeros(n)
        row[0]=float(floor)
        for j,(orbit,count) in enumerate(zip(orbits,counts)):
            section=slice(ny+len(grid)*j,ny+len(grid)*(j+1))
            row[section]=-count*obj[section]/len(orbit)
        A.append(csr_matrix(row))
    E.append(csr_matrix(vir))
    rhs=np.zeros(len(E))
    rhs[rhs0]=1
    mats=[vstack(E),vstack(A),eye(n),-eye(n)]
    right=[rhs,np.zeros(len(A)),np.ones(n),np.zeros(n)]
    cones=[clarabel.ZeroConeT(len(E)),clarabel.NonnegativeConeT(len(A)+2*n)]
    blocks=[]
    kinds=[]
    cap=16 if backend=="clarabel" and mask in (69,76) else 10000
    def add_blocks(kind,source):
        for raw in source:
            for basis,norms,C in principal_blocks(*raw,cap):
                mats.append(hstack([csr_matrix(C),csr_matrix((len(C),n-ny))]))
                right.append(np.zeros(len(C)))
                cones.append(clarabel.PSDTriangleConeT(len(basis)))
                blocks.append((basis,norms))
                kinds.append(kind)
    add_blocks("scalar",young_squares(basis_ids,mons,colored_classes(mask),ny,singleton_involution(mask)))
    for kind in ("center","tensor","harmonic4"):
        add_blocks(kind,harmonic_squares(mask,box,kind,basis_ids,ny,extended))
    mat=vstack(mats,format="csc")
    print(f"colored {mask}: {ny} moments, {len(ranks)} rank rows, {mat.shape}, nnz={mat.nnz}",flush=True)
    settings=clarabel.DefaultSettings()
    settings.verbose=False
    settings.max_threads=1
    settings.time_limit=600 if mask in (69,76) else 180
    if backend=="dsdp":
        status,objective,z=dsdp_moments(mat,np.concatenate(right),obj,len(E),len(E)+len(A)+2*n,blocks)
    else:
        result=clarabel.DefaultSolver(csc_matrix((n,n)),obj,mat,np.concatenate(right),cones,settings).solve()
        status,objective,z=result.status,result.obj_val_dual,result.z
    print(f"colored {mask}: {status}, dual={objective}",flush=True)
    if objective is None or not objective>float(inst.U):
        return None
    scale=1<<46
    record=dict(mask=mask, scale=scale,box=[],rank=[],squares=[],marginals=[],
                virial=round(z[len(E)-1]*scale),degree=degree)
    for orbit_index in range(len(orbits)):
        start=len(ranks)+1+orbit_index*(degree+1)
        record["marginals"].append([round(t*scale) for t in z[start:start+degree+1]])
    for (rows,cols,x,norm),v in zip(ranks,z):
        weight=round(v/norm*4096**4*scale)
        if weight:
            record["rank"].append([rows,cols,x,weight])
    for (pos,neg),v in zip(boxes,z[len(E):]):
        weight=round(max(0,v)*scale)
        if weight:
            record["box"].append([pos,neg,weight])
    record["profiles"]=[[[str(v) for v in p[b]] for b in sorted(set(box))] for p in profiles]
    record["force"]=[]
    for spec,zv in zip(forces,z[len(E)+nboxes:]):
        weight=round(max(0,zv)*scale)
        if weight:
            record["force"].append([*spec,weight])
    record["subsets"]=[round(max(0,v)*scale) for v in z[len(E)+len(A)-len(subsets):len(E)+len(A)]]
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
        record["squares"].append(dict(kind=kind,basis=basis,factors=factors))
    base.require(idx==len(z),"unread colored dual")
    return record


def colored_floor(inst,mask,support,record):
    """Evaluate a dual on the uniform Aut(G) orbit of each physical configuration.

    The pairwise distances need not be invariant. Products are formed before
    averaging, and the bounds used to normalize each distance are invariant.
    Center and harmonic matrices are Grams before averaging: for harmonic
    degree l the entry is a positive multiple of |v|^l |w|^l P_l(cos theta)
    by the spherical harmonic addition formula in three dimensions.
    """
    req=base.require
    req((inst.d,inst.n,inst.rho,inst.is_stationary)==(3,7,3,True) and record["mask"]==mask,
        "different colored moment premises")
    box=colored_support(support)
    orbits=edge_orbits(mask)
    req(all(len({box[e] for e in orbit})==1 for orbit in orbits) and all(a<b for a,b in box),
        "colored normalization does not commute with the graph group")
    scale=record["scale"]
    degree=record["degree"]
    req(type(scale) is int and scale>0 and degree in (4,6),"invalid colored moment scale")
    ids,reps=moment_orbits(mask,degree)
    denom=scale**2*49*16*4096**4
    residual=[0]*len(reps)
    def valid_edges(edges,maximum):
        req(len(edges)<=maximum and all(type(i) is int and 0<=i<21 for i in edges),"invalid colored monomial")
    for pos,neg,weight in record["box"]:
        valid_edges([*pos,*neg],degree)
        req(type(weight) is int and weight>=0,"invalid colored box multiplier")
        for m,v in moment_box_product(pos,neg).items():
            residual[ids[m]]-=v*weight*(denom//scale)
    for rows,cols,x,weight in record["rank"]:
        req(all(len(a)==4 and tuple(sorted(set(a)))==tuple(a) and all(type(i) is int and 1<=i<=6 for i in a)
                for a in (rows,cols)) and type(weight) is int,"invalid colored rank minor")
        valid_edges(x,degree-4)
        k=moment_code(x)
        for m,v in colored_minor(box,tuple(rows),tuple(cols)).items():
            residual[ids[m+k]]+=v*weight*(denom//(4096**4*scale))
    profiles=[]
    for p in record.get("profiles",[]):
        req(len(p)==len(set(box)) and all(1<=len(cs)<=6 for cs in p),"invalid force profiles")
        profiles.append(dict(zip(sorted(set(box)),[tuple(map(F,cs)) for cs in p])))
    force_data={}
    for t,i,k,sign,e,negative,weight in record.get("force",[]):
        req(all(type(v) is int for v in (t,i,k,sign,e,negative,weight)) and 0<=t<len(profiles)
            and 0<=i<7 and 0<=k<7 and i!=k and sign in (-1,1) and -1<=e<21 and
            negative in (0,1) and weight>=0,"invalid colored force row")
        if (t,i,k) not in force_data:
            force_data[t,i,k]=approximate_force(box,i,k,profiles[t])
        poly,error=force_data[t,i,k]
        for m,v in force_product_row(poly,error,sign,e,negative).items():
            residual[ids[m]]+=v*weight*(denom//scale)
    monomials={moment_code(a) for k in range(1+degree//2)
               for a in combinations_with_replacement(range(21),k)}
    for block in record["squares"]:
        kind=block["kind"]
        basis,factors=block["basis"],block["factors"]
        req(set(block)=={"kind","basis","factors"} and kind in ("scalar","tensor","center","harmonic4") and
            all(len(f)==len(basis) and all(type(v) is int for v in f) for f in factors),
            "invalid colored square factors")
        for polynomial in basis:
            for label,v in polynomial:
                req(type(v) is int,"invalid square coefficient")
                if kind=="scalar":
                    req(type(label) is int and label in monomials,"invalid colored scalar basis")
                else:
                    req(len(label)==2 and all(type(i) is int for i in label) and
                        0<=label[0]<(7 if kind=="center" else 21) and -1<=label[1]<(42 if degree==6 else 21) and
                        (kind!="harmonic4" or label[1]==-1),"invalid physical Gram basis")
        divisor=1 if kind=="scalar" else harmonic_scaling(kind)
        factor=denom//(scale**2*divisor)
        for i,first in enumerate(basis):
            for j,second in enumerate(basis[:i+1]):
                weight=sum(f[i]*f[j] for f in factors)*(1+(i!=j))*factor
                if not weight:
                    continue
                for l,v in first:
                    for m,w in second:
                        coeff=weight*v*w
                        if kind=="scalar":
                            residual[ids[l+m]]-=coeff
                        else:
                            offset=harmonic_offset(l[1])+harmonic_offset(m[1])
                            for k,t in harmonic_kernel(box,kind,l[0],m[0]).items():
                                residual[ids[k+offset]]-=coeff*t
    req(len(record["marginals"])==len(orbits) and type(record["virial"]) is int,"invalid colored marginals")
    lower=F(0)
    energy_weights=list(map(len,orbits))
    if "subsets" in record:
        subs=colored_subsets(mask)
        req(len(record["subsets"])==len(subs),"incomplete colored subset dual")
        for weight,(counts,floor) in zip(record["subsets"],subs):
            req(type(weight) is int and weight>=0,"invalid subset multiplier")
            lower+=F(weight,scale)*floor
            for j,count in enumerate(counts):
                energy_weights[j]-=F(weight,scale)*count
    for orbit,values,energy_weight in zip(orbits,record["marginals"],energy_weights):
        req(len(values)==degree+1 and all(type(v) is int for v in values),"invalid colored scalar polynomial")
        e=orbit[0]
        for k,v in enumerate(values):
            residual[ids[k*moment_code((e,))]]+=v*(denom//scale)
        lower+=marginal_floor(*box[e],[F(v,scale) for v in values],energy_weight,
                              len(orbit)*F(record["virial"],scale))
    return lower+F(residual[0]+sum(min(0,c) for c in residual[1:]),denom)


def colored_cover(case,mask,edge,cuts,extended=True,backend="clarabel"):
    inst=instance(case)
    contracted=read_archive(contraction_path(mask))
    outer=tuple(tuple(map(F,t)) for t in contracted["box"])
    base.require(not cuts or (edge,) in edge_orbits(mask),"colored split requires a fixed edge")
    limits=[outer[edge][0],*cuts,outer[edge][1]]
    base.require(all(a<b for a,b in zip(limits,limits[1:])),"invalid colored cover")
    record=dict(mask=mask,outer_rounds=len(contracted["history"]),edge=edge,cuts=list(map(str,cuts)),leaves=[])
    complete=True
    for a,b in zip(limits,limits[1:]):
        box=(*outer[:edge],(a,b),*outer[edge+1:])
        proof=construct_colored_moment(case,mask,box,extended=extended,backend=backend)
        if proof is None:
            complete=False
            continue
        lower=colored_floor(inst,mask,box,proof)
        print(f"colored {mask} exact floor {float(lower):.10f}",flush=True)
        if lower<=inst.U:
            complete=False
            continue
        proof["floor"]=str(lower)
        record["leaves"].append(proof)
    if complete:
        write_archive(ARCHIVES/f"{mask}.symmetric.json.gz",record,compression=3)
    return complete


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", choices=("all", "setup", "candidate", "exclusions", "subclusters",
                                           "secondary","moments"), default="all")
    parser.add_argument("--contraction-rounds", type=int, default=0,
                        help="tighten the candidate edge orbits for this many total rounds")
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=3)
    parser.add_argument("--ordered-rounds", type=int, default=0,
                        help="total ordered contraction rounds before resuming an open graph")
    parser.add_argument("--masks", type=int, nargs="+", help="work on only these surviving graph masks")
    parser.add_argument("--moment-backend",choices=("auto","clarabel","dsdp"),default="auto")
    parser.add_argument("--region",help="refine this previously split secondary node before resuming")
    parser.add_argument("--nodes", type=int, default=511, help="additional node budget per graph or candidate tree")
    parser.add_argument("--seconds-per-node", type=float, default=3)
    parser.add_argument("--graph-seconds", type=float, default=120)
    args = parser.parse_args()
    base.require(min(args.nodes, args.seconds_per_node, args.graph_seconds) > 0
                 and min(args.contraction_rounds,args.ordered_rounds) >= 0, "invalid search limits")
    soft, hard = getrlimit(RLIMIT_AS)
    limit = (5 << 30) if args.phase=="moments" else (5 << 30) // (args.workers + 1)
    setrlimit(RLIMIT_AS, (min(soft, limit) if soft >= 0 else limit, hard))
    args.force_exclusions = True
    ARCHIVES.mkdir(parents=True, exist_ok=True)
    case = read_archive(SETUP) if SETUP.exists() else setup()
    masks = survivor_masks(case)
    print(f"tau={TAU}, U={case['U']}, separation={instance(case).r_min}, "
          f"candidate={case['weak_mask']}, survivors={len(masks)}", flush=True)
    if not BALL.is_file():
        construct_ball(case)
    auxiliary = ARCHIVES / "auxiliary.json.gz"
    if not auxiliary.exists():
        rlo = F(json.loads(case["separation"]["certificates"][0])["r"])
        write_archive(auxiliary, auxiliary_comparison(rlo, instance(case).diameter, instance(case).U))
    if (args.phase in ("all", "subclusters") or args.contraction_rounds) and not (ARCHIVES / "subclusters.json.gz").is_file():
        fragment_table(case)
    if args.phase in ("setup", "subclusters"):
        return
    if args.phase=="moments":
        jobs=args.masks or [0]
        base.require(set(jobs)<=set(masks)-{case["weak_mask"]},"invalid moment graph list")
        for g in jobs:
            if exclusion_complete(g):
                continue
            if g==0:
                construct_moment_exclusion(case)
            else:
                backend=args.moment_backend
                if backend=="auto":
                    backend="dsdp" if g in (69,76) else "clarabel"
                if colored_cover(case,g,0,[F(5,2),F(3),F(7,2)] if g==1 else [],
                                 extended=g==1,backend=backend):
                    continue
                raise SystemExit(2)
        return
    if args.phase == "secondary":
        jobs = args.masks or [7,202,2320]
        base.require(len(jobs)==len(set(jobs)) and set(jobs)<=set(masks),"invalid secondary graph list")
        records = read_archive(ARCHIVES/"subclusters.json.gz")
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            futures = [pool.submit(resume_secondary,case,g,records,args.nodes,args.seconds_per_node,
                                   args.region,args.contraction_rounds) for g in jobs if not exclusion_complete(g)]
            counts = [future.result() for future in as_completed(futures)]
        if any(counts):
            raise SystemExit(2)
        return
    jobs = ([case["weak_mask"]] if args.phase != "exclusions" else [])
    if args.phase != "candidate":
        jobs.extend(sorted((m for m in masks if m != case["weak_mask"]),
                           key=lambda m: (-m.bit_count(), m)))
    if args.masks is not None:
        base.require(set(args.masks) <= set(jobs), "mask outside selected phase")
        jobs = [g for g in jobs if g in args.masks]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for result in as_completed([pool.submit(search, case, args, mask) for mask in jobs]):
            print(result.result(), flush=True)
    if args.phase == "all":
        subprocess.run([sys.executable, "-B", "-S", str(HERE / "verify_morse7_rho3.py"),
                        "--partial", "--seal"], check=True)
    incomplete = any(not exclusion_complete(m) for m in jobs if m != case["weak_mask"])
    if incomplete or (case["weak_mask"] in jobs and not CAND.exists()):
        raise SystemExit(2)


if __name__ == "__main__":
    main()
