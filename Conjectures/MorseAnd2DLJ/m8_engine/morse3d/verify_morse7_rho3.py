"""Replay M7(3) certificates, admitting a global conclusion only with complete coverage."""
import argparse
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from functools import partial
import json
import math
import os
from pathlib import Path
from resource import RUSAGE_SELF, RUSAGE_CHILDREN, getrusage
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

import verify_morse_base as legacy

HERE = Path(__file__).resolve().parent


def pressure_auxiliary(run, cert, upper):
    """Check the virial, axial force and inserted distances on Cartesian triangles."""
    import morse3_separation as virtual
    from random import Random
    I, one = virtual.I, virtual.ONE
    require = run.base.require
    rng = Random(7317)
    theta = F(cert["parameters"]["theta"])
    kappa = F(cert["parameters"]["kappa"])
    sigma, c, delta, weight = (F(cert["parameters"][name]) for name in
                               ("sigma", "c", "delta", "axial_weight"))
    def potential(r):
        u = virtual.POT._u(r)
        return (u-one).square()-one, u*(u-one)

    def check_radial(r, value, force):
        residual = value+sigma*r*force-c*potential(kappa*r)[0]+delta
        require(residual.lo >= 0, "virtual-pair radial comparison failed")

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b, strict=True))
    def equal(a, b):
        diff = a-b
        require(diff.lo <= 0 <= diff.hi, "auxiliary triangle identity failed")

    lo, hi = F(cert["initial_radius"]), F(cert["target"])
    for _ in range(256):
        rv = lo+(hi-lo)*F(rng.randrange(4097), 4096)
        r = I.rational(rv)
        a = (F(0), F(0), F(0))
        b = (rv, F(0), F(0))
        x = (rv*F(rng.randrange(-512, 2049), 2048), F(1)+F(rng.randrange(512), 1024),
             F(rng.randrange(-512, 513), 1024))
        points = a, b, x
        force = [[I.rational(0) for _ in range(3)] for _ in range(3)]
        distances, factors, energies = [], [], []
        for i, j in ((0, 1), (0, 2), (1, 2)):
            d = tuple(u-v for u, v in zip(points[i], points[j]))
            s = I.rational(dot(d, d)).sqrt()
            value, f = potential(s)
            check_radial(s, value, f)
            distances.append(s)
            energies.append(value)
            factors.append(f)
            for k in range(3):
                g = d[k]*f/s
                force[i][k] += g
                force[j][k] -= g
        equal(dot(distances, factors), sum(dot(p, g) for p, g in zip(points, force)))
        _, near, far = distances
        s, t = near/r, (far-near)/r
        diff = t*(2*s+t)
        h = (one-diff).half()
        equal(2*factors[0]+h*factors[1]/s+(one-h)*factors[2]/(s+t), force[1][0]-force[0][0])
        inserted = I.rational(0)
        for w in (theta, 1-theta):
            dx = (x[0]-w*rv, *x[1:])
            distance = kappa*I.rational(dot(dx, dx)).sqrt()
            equal(distance, kappa*r*(s.square()-w*(1-w)+w*diff).sqrt())
            inserted += potential(distance)[0]
        axial = force[1][0]-force[0][0]-2*factors[0]
        single = energies[1]+energies[2]+sigma*(near*factors[1]+far*factors[2])+weight*axial-c*inserted.half()
        bound = c*run.LOWER[6]-10*delta+energies[0]+(sigma*r+2*weight)*factors[0]+5*single
        require(bound.bounds()[0] > upper, "physical five-triangle comparison failed")
    for i in range(65):
        radius = I.rational(5+F(i,4))
        check_radial(radius, *potential(radius))
    return dict(physical_triangles=256, virtual_distance_identities=512, radial_comparisons=833,
                axial_identities=256, virial_identities=256, violations=0)


def replay_contraction(run, case, graph, row, fragments, audit):
    inst = run.instance(case)
    require = run.base.require
    orbits = {o[0]: o for o in run.edge_orbits(graph)}
    require(graph == row["mask"], "wrong contraction mask")
    box = run.base.sdp.initial_box(inst, graph)
    supports, empty = [box], False
    start = row.get("refined_from", len(row["history"]))
    require(type(start) is int and 0 <= start <= len(row["history"]), "invalid contraction model boundary")
    points = tuple(tuple(map(F, p)) for p in case["witness"])
    for i, receipts in enumerate(row["history"]):
        require(not empty, "contraction continued past infeasibility")
        model = run.contraction_model(inst, graph, box, fragments, points if i >= start else None)
        prior = list(box)
        seen = set()
        if audit is not None:
            audit(model)
        for e, sign, proof in receipts:
            require(not empty and e in orbits and type(sign) is int and sign in (-1, 1)
                    and (e,sign) not in seen, "invalid orbit contraction")
            seen.add((e,sign))
            value = run.base.sdp.replay_certificate(model, proof, objective={model.variables["s"][e]:sign})
            if proof["farkas"]:
                empty = True
            else:
                run.apply_contraction(prior, orbits[e], sign, value)
                empty = any(a>b for a,b in prior)
        box = tuple(prior)
        supports.append(box)
    require(row["box"] == [[str(a),str(b)] for a,b in box], "contracted support differs")
    return supports, empty


def candidate_dual(run, kind, obj, receipt, supports, fragments, ref, audit=None):
    if "box_rounds" in receipt:
        rounds = receipt["box_rounds"]
        run.base.require(kind == "distance" and set(receipt) == {"box_rounds"} and type(rounds) is int
                         and 0 < rounds < len(supports), "missing candidate box contraction")
        model = obj[0]
        box = run.node_support(model.instance, model.weak_mask, model.box, model.order, supports[rounds])
        return None if box is None else -run.base.localization._box_distance_upper(box, ref.distances)
    if "polished_rounds" in receipt:
        rounds = receipt["polished_rounds"]
        run.base.require(type(rounds) is int and 0 < rounds < len(supports)
                         and set(receipt) <= {"polished_rounds", "dual", "frame"}, "missing polish contraction")
        reduced = run.polished_objective(kind, obj, supports[rounds], fragments, ref,
                                         frame=receipt.get("frame") is True)
        if reduced is None:
            run.base.require(receipt["dual"] is None, "unexpected polish dual")
            return None
        if audit is not None:
            audit(reduced[0])
        return run.base.localization.replay_sdp_objective(kind, reduced, receipt["dual"])
    if "orbit_contraction" not in receipt:
        return run.base.check_candidate_dual(kind, obj, receipt, run.LOWER[6],
                                             lower=run.LOWER, replay=True, audit=audit)
    rounds = receipt["orbit_contraction"]
    run.base.require(kind == "distance" and type(rounds) is int and 0 < rounds < len(supports),
                     "missing certified contraction")
    reduced = run.restricted_candidate_objective(obj, supports[rounds], fragments)
    dual = receipt["dual"]
    if reduced is None:
        run.base.require(dual is None, "unexpected dual on an empty support")
        return None
    if audit is not None:
        audit(reduced[0])
    return run.base.localization.replay_sdp_objective(kind, reduced, dual)


def replay_ordered(run, inst, mask, record, supports, fragments):
    base = run.base
    rounds = record["outer_rounds"]
    base.require(record["mask"] == mask and type(rounds) is int and 0 <= rounds < len(supports),
                 "invalid ordered contraction premises")
    outer = supports[rounds]
    order = base.SearchState.start(inst, mask).order
    box = run.node_support(inst, mask, outer, order, outer)
    boxes = [box]
    for receipts in record["history"]:
        base.require(box is not None, "ordered contraction continued past contradiction")
        model = run.ordered_model(inst, mask, box, order, fragments)
        new = list(box)
        for e, sign, proof in receipts:
            base.require(new is not None and type(e) is int and 0 <= e < len(box)
                         and type(sign) is int and sign in (-1,1), "invalid ordered objective")
            value = base.sdp.replay_certificate(model, proof, objective={model.variables["s"][e]:sign})
            if proof["farkas"]:
                new = None
            else:
                run.apply_contraction(new,(e,),sign,value)
                if new[e][0] > new[e][1]:
                    new = None
        box = None if new is None else run.node_support(inst, mask, tuple(new), order, outer)
        boxes.append(box)
    base.require(record["empty"] is (box is None) and
                 record["box"] == (None if box is None else [[str(a),str(b)] for a,b in box]),
                 "ordered support differs")
    return boxes


def verify_candidate_prefix(run, case, ball, checkpoint, supports, fragments, audit):
    """Check every emitted leaf and reconstruct all open boxes from the root."""
    base = run.base
    loc, require = base.localization, base.require
    root = run.candidate_root(case)
    record = run.read_archive(checkpoint)
    context = dict(instance=base.branch._instance_json(root.instance), mask=root.weak_mask,
                   order=[list(pair) for pair in root.order],
                   support=[[str(a), str(b)] for a, b in root.box], rigidity=ball)
    require(record["context"] == context and record["receipt_encoding"] == "json",
            "candidate prefix premises differ")
    nodes = {raw["node_id"]: base.CertNode.from_json(raw) for raw in record["nodes"]}
    frontier = {i: tuple((F(a), F(b)) for a, b in box) for i, box in record["frontier"]}
    require(len(frontier) == len(record["frontier"]) and len(nodes) == len(record["nodes"])
            and set(nodes).isdisjoint(frontier), "duplicate prefix nodes")
    receipts = record["receipts"]
    used, seen, counts = set(), set(), Counter()
    _, refs, local = loc._root_references(root, ball, run.POT)
    d_max, gram = F(ball["D_max"]), loc._gram_cutoff(ball)
    pending = [(0, root.box)]
    while pending:
        idx, box = pending.pop()
        require(idx not in seen, "duplicate localization branch")
        seen.add(idx)
        if idx in frontier:
            require(box == frontier[idx], "open box differs from reconstructed splits")
            continue
        node = nodes[idx]
        box = loc._clip_order(box, root.order)
        if node.kind == "split":
            require(box is not None and node.certificate is None, "invalid prefix split")
            pending.extend(zip(node.children, loc._child_boxes(box, node.split_edge, node.split_value), strict=True))
            continue
        key = node.certificate
        require(key not in used and key == str(idx), "missing unique localization receipt")
        used.add(key)
        receipt = json.loads(receipts[key])
        rep, closure = receipt["representative"], receipt["closure"]
        if "objective" in receipt:
            require(box is not None and type(rep) is int and 0 <= rep < len(refs), "bad reference")
            kind = receipt["objective"]
            obj = loc._objective(root, box, refs, kind, rep, base.localization_model, base.sdp)
            bound = candidate_dual(run, kind, obj, receipt["proof"], supports, fragments, refs[rep], audit)
            require(closure == loc._objective_leaf(kind, bound, root.instance.U, d_max, gram)
                    and receipt["lower"] == (None if bound is None else str(bound)), "invalid dual leaf")
        else:
            require((closure, rep) == loc._analytic_leaf(root, box, run.POT, refs, local, d_max),
                    "invalid analytic leaf")
        kinds = {"excluded_energy": "dual", "excluded_distance": "dual", "excluded_farkas": "farkas",
                 "order_infeasible": "order_infeasible", "krawczyk": "localized",
                 "gram_ball": "localized", "rigidity_ball": "localized"}
        require(node.kind == kinds[closure], "leaf kind differs")
        counts[node.kind] += 1
    require(seen == set(nodes) | set(frontier) and used == set(receipts)
            and seen == set(range(record["next_id"])), "unused checkpoint records")
    return dict(leaves=sum(counts.values()), localized_leaves=counts["localized"],
                open_leaves=len(frontier), processed_nodes=len(nodes))


def verify_exclusion_prefix(run, inst, mask, path, audit, supports, fragments, ordered_supports=()):
    """Rebuild each split and replay closed leaves, preserving each unresolved box."""
    base = run.base
    require = base.require
    data = run.read_archive(path)
    require(data["node_encoding"] == "json" and base.branch._read_instance(data["instance"]) == inst
            and data["mask"] == mask, "exclusion checkpoint premises differ")
    state = base.SearchState.restore(data)
    nodes = {i: json.loads(raw) for i, raw in state.nodes.items()}
    frontier = {i: box for _, i, box, _, _ in state.frontier}
    require(len(frontier) == len(state.frontier) and set(nodes).isdisjoint(frontier),
            "duplicate exclusion frontier node")
    pending = [(0, base.sdp.initial_box(inst, mask))]
    seen = set()
    closed = 0
    while pending:
        idx, box = pending.pop()
        require(idx not in seen, "repeated exclusion node")
        seen.add(idx)
        if idx in frontier:
            require(frontier[idx] == box, "incorrect open exclusion box")
            continue
        row = nodes[idx]
        node = base.CertNode.from_json(row["node"])
        require(node.node_id == idx, "incorrect node id")
        if node.kind == "split":
            require(node.certificate is None and type(node.split_edge) is int
                    and 0 <= node.split_edge < len(box) and len(node.children) == 2
                    and all(type(child) is int for child in node.children)
                    and node.children[1] > node.children[0] > idx, "invalid exclusion split")
            children = base.branch._children(box, node.split_edge, node.split_value)
            pending.extend(zip(node.children, children, strict=True))
            continue
        closed += 1
        opts = row.get("model", {})
        if "contracted_rounds" in opts:
            rounds = opts["contracted_rounds"]
            require(set(opts) <= {"contracted_rounds", "rank_cuts", "ordered_rounds", "force_residuals"}
                    and type(rounds) is int
                    and 0 <= rounds < len(supports), "missing exclusion contraction")
            outer = supports[rounds]
            if "ordered_rounds" in opts:
                k = opts["ordered_rounds"]
                require(type(k) is int and 0 <= k < len(ordered_supports)
                        and ordered_supports[k] is not None and state.order == base.SearchState.start(inst,mask).order,
                        "missing ordered support")
                outer = ordered_supports[k]
            narrowed = run.node_support(inst, mask, box, state.order, outer)
            if narrowed is None:
                require(node.kind == "order_infeasible" and node.certificate is None,
                        "invalid empty contracted leaf")
            else:
                require(node.kind in ("dual", "farkas") and node.certificate == str(idx)
                        and row["certificate"]["farkas"] is (node.kind == "farkas"),
                        "invalid contracted dual leaf")
                model = run.node_model(inst, mask, narrowed, state.order, fragments, opts["rank_cuts"])
                if opts.get("force_residuals") is True:
                    model = run.with_force_residuals(model)
                bound = base.sdp.replay_certificate(model, row["certificate"])
                require(node.kind == "farkas" or bound > inst.U, "contracted leaf remains open")
                audit(model)
            continue
        if node.kind == "order_infeasible":
            if row.get("geometry_infeasible"):
                require(row.get("inductive_support") is True and row.get("rank_geometry") is True
                        and row.get("radon_geometry") is True, "unsupported geometry leaf")
                require(base.exclusion_support(inst, mask, box, state.order, rank=True,
                                               prior=run.LOWER, radon=True) is None, "geometry remains feasible")
            else:
                require(base.branch._invalid_order(box, state.order), "order remains feasible")
            continue
        opts = row["model"]
        require(node.kind in ("dual", "farkas") and node.certificate == str(idx)
                and row["certificate"]["farkas"] is (node.kind == "farkas"), "invalid dual leaf")
        if opts.get("force_rows"):
            flags = ("force_rows", "sdp", "order_rlt", "contract_geometry", "rank_geometry",
                     "inductive_support", "integrated_pairs", "radon_geometry")
            require(all(opts.get(k) is True for k in flags)
                    and set(opts) <= {*flags, "rank_cuts", "pair_moment_support", "morse_lift_support"},
                    "unsupported force receipt")
            narrowed = base.exclusion_support(inst, mask, box, state.order, rank=True,
                                              prior=run.LOWER, radon=True)
            require(narrowed is not None, "unexpected empty support for a dual")
            model = base.force_model(inst, mask, narrowed, state.order, opts["rank_cuts"], run.LOWER, True)
            model = base.with_pair_moment_rows(model, opts.get("pair_moment_support", ()))
            model = base.with_morse_lift_rows(model, opts.get("morse_lift_support", ()))
        else:
            require(set(opts) == {"sdp", "order_rlt", "rank_cuts"}, "unknown exclusion options")
            model = base.sdp.make_model(inst, mask, box, is_stationary=True, order=state.order, **opts)
        bound = base.sdp.replay_certificate(model, row["certificate"])
        require(node.kind == "farkas" or bound > inst.U, "prefix energy bound too low")
        audit(model)
    require(seen == set(frontier) | set(nodes) and seen == set(range(state.next_id)),
            "unreachable exclusion nodes")
    return dict(processed_nodes=len(nodes), closed_leaves=closed, open_leaves=len(frontier))


def replay_secondary(run, inst, mask, path, ordered, records, audit, orbit=(), partial_tree=False):
    data = run.read_archive(path)
    context = data["context"]
    key = "ordered_rounds" if "ordered_rounds" in context else "orbit_rounds"
    rounds = context[key]
    supports = ordered if key == "ordered_rounds" else orbit
    base = run.base
    base.require(context["mask"] == mask and type(rounds) is int and 0<=rounds<len(supports)
                 and context["box"] == [[str(a),str(b)] for a,b in supports[rounds]],
                 "secondary cover has different initial support")
    group = base.localization._graph_actions(7,mask)
    def transported_boxes(box):
        return list(dict.fromkeys(tuple(box[e] for e in p) for p in all_actions))
    all_actions = group
    transported = transported_boxes(supports[rounds])
    later_boxes = {}
    pending = [("r",base.sdp.initial_box(inst,mask),group)]
    nodes = data["nodes"]
    visited = set()
    closed = 0
    missing = 0
    while pending:
        key,box,group = pending.pop()
        if key not in nodes:
            base.require(partial_tree,"missing secondary cover node")
            missing += 1
            continue
        base.require(key not in visited,"repeated secondary node")
        visited.add(key)
        row = json.loads(nodes[key]) if data.get("node_encoding")=="json" else nodes[key]
        if set(row)=={"edges","cut"}:
            base.require(all(type(e) is int for e in row["edges"]),"invalid secondary edge")
            pending.extend((f"{key}_{i}",b,g) for i,b,g in
                           run.secondary_children(box,group,row["edges"],F(row["cut"])))
            continue
        if set(row)=={"region"}:
            cert = row["region"]
            k,perm = cert["ordered_rounds"],cert["perm"]
            base.require(type(k) is int and 0<=k<len(ordered) and ordered[k] is not None
                         and all(type(i) is int for i in perm) and sorted(perm)==list(range(7)),
                         "invalid conditional premises")
            witness=run.read_archive(run.SETUP)["witness"]
            points=tuple(tuple(map(F,witness[i])) for i in perm)
            tight,orbits=run.region_premises(inst,mask,box,group,ordered[k])
            by_edge={o[0]:o for o in orbits}
            for receipts in cert["history"]:
                base.require(tight is not None,"conditional rounds after contradiction")
                model=run.region_model(inst,mask,tight,records,points)
                audit(model)
                new=list(tight)
                for e,sign,proof in receipts:
                    base.require(new is not None and type(e) is int and e in by_edge
                                 and type(sign) is int and sign in (-1,1),"invalid conditional objective")
                    bound=base.sdp.replay_certificate(model,proof,objective={model.variables["s"][e]:sign})
                    if proof["farkas"]:
                        new=None
                    else:
                        run.apply_contraction(new,by_edge[e],sign,bound)
                        if any(a>b for a,b in new):
                            new=None
                tight=None if new is None else run.node_support(inst,mask,tuple(new),(),tight)
            base.require(tight is None and cert["empty"] is True and cert["box"] is None,
                         "open conditional region")
            closed+=1
            continue
        domain = transported
        if "ordered_rounds" in row:
            k = row["ordered_rounds"]
            base.require(type(k) is int and 0<=k<len(ordered) and ordered[k] is not None,
                         "secondary leaf lacks ordered support")
            if k not in later_boxes:
                later_boxes[k] = transported_boxes(ordered[k])
            domain = later_boxes[k]
            row = {name:value for name,value in row.items() if name!="ordered_rounds"}
        model = run.secondary_model(inst,mask,box,group,domain,records)
        if model is None:
            base.require(row=={"empty":True},"missing empty secondary leaf")
        else:
            base.require("proof" in row and set(row)<={"proof","scalar_support"},"missing secondary proof")
            if "scalar_support" in row:
                model = base.with_morse_lift_rows(model,row["scalar_support"])
            value = base.sdp.replay_certificate(model,row["proof"])
            base.require(row["proof"]["farkas"] or value>inst.U,"secondary leaf remains open")
            audit(model)
        closed += 1
    base.require(visited==set(nodes),"unreachable secondary records")
    return dict(processed_nodes=len(nodes),closed_leaves=closed,open_leaves=missing)


def replay_colored(run,inst,mask,record,supports):
    require=run.base.require
    n=record["outer_rounds"]
    require(record["mask"]==mask and type(n) is int and 0<=n<len(supports) and supports[n] is not None,
            "unknown colored contraction support")
    outer=supports[n]
    edge,cuts=record["edge"],list(map(F,record["cuts"]))
    require(type(edge) is int and 0<=edge<21 and (not cuts or (edge,) in run.edge_orbits(mask)),
            "invalid colored covering axis")
    limits=[outer[edge][0],*cuts,outer[edge][1]]
    require(len(record["leaves"])==len(limits)-1 and all(a<b for a,b in zip(limits,limits[1:])),
            "incomplete colored interval cover")
    floors=[]
    for a,b,leaf in zip(limits[:-1],limits[1:],record["leaves"],strict=True):
        box=(*outer[:edge],(a,b),*outer[edge+1:])
        lower=run.colored_floor(inst,mask,box,leaf)
        require(leaf["floor"]==str(lower) and lower>inst.U,"colored interval remains open")
        floors.append(lower)
    return dict(leaves=len(floors),energy_lower=str(run.base.round_down(min(floors))),
                orbit_audit=colored_orbit_audit(run,inst,mask,outer))


def colored_orbit_audit(run,inst,mask,outer):
    from random import Random
    rng=Random(73000+mask)
    group=run.base.localization._graph_actions(7,mask)
    pairs=run.base.census.edges(7)
    box=run.colored_support(outer)
    require=run.base.require
    require(all(all(box[e]==box[p[e]] and (mask>>e&1)==(mask>>p[e]&1) for e in range(21))
                for p in group),"incompatible colored orbit")
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    def value(poly,x):
        return sum(c*math.prod(x[e]**((m>>(3*e))&7) for e in range(21) if (m>>(3*e))&7)
                   for m,c in poly.items())
    for _ in range(16):
        points=[[F(rng.randrange(-128,129),128) for _ in range(3)] for _ in range(7)]
        vectors=[[s-t for s,t in zip(points[i],points[j])] for i,j in pairs]
        q=[dot(v,v) for v in vectors]
        x=[(v-a)/(b-a) for v,(a,b) in zip(q,box)]
        i,j=rng.randrange(21),rng.randrange(21)
        d=dot(vectors[i],vectors[j])
        norm=q[i]*q[j]
        for kind,target in (("tensor",3*d*d-norm),("harmonic4",35*d**4-30*d*d*norm+3*norm**2)):
            require(value(run.harmonic_kernel(box,kind,i,j),x)==target*run.harmonic_scaling(kind),
                    "colored harmonic identity differs from Cartesian evaluation")
        # Check nonnegativity of random Gram forms independently in Cartesian
        # coordinates. The vectors are formed before any averaging over labels.
        selected=rng.sample(range(21),4)
        weights=[F(rng.randrange(-8,9),4) for _ in selected]
        harmonic=[F(0),F(0)]
        for e,u in zip(selected,weights):
            for f,v in zip(selected,weights):
                d=dot(vectors[e],vectors[f])
                n=q[e]*q[f]
                harmonic[0]+=u*v*(3*d*d-n)
                harmonic[1]+=u*v*(35*d**4-30*d*d*n+3*n*n)
        require(min(harmonic)>=0,"physical harmonic Gram has a negative quadratic form")
        a,b=rng.randrange(7),rng.randrange(7)
        mean=[sum(col)/7 for col in zip(*points)]
        centered=dot([v-m for v,m in zip(points[a],mean)],[v-m for v,m in zip(points[b],mean)])
        require(value(run.harmonic_kernel(box,"center",a,b),x)==centered*run.harmonic_scaling("center"),
                "colored centered Gram differs")
        rows=tuple(sorted(rng.sample(range(1,7),4)))
        cols=tuple(sorted(rng.sample(range(1,7),4)))
        require(value(run.colored_minor(box,rows,cols),x)==0,"colored Gram minor differs")
        h=rng.choice(group)
        require(sum(x[p[i]]**2*x[p[j]] for p in group)==
                sum(x[p[h[i]]]**2*x[p[h[j]]] for p in group),"colored orbit average differs")
    return dict(configurations=16,automorphisms=len(group),harmonic_gram_forms=32,violations=0)


def replay(args):
    started = monotonic()
    sys.meta_path.insert(0, legacy.NoClarabel())
    math.exp = legacy.forbid_exp
    import run_morse7_rho3 as run
    from Conjectures.MorseAnd2DLJ.m8_engine.core import master_verify as master
    from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import assert_no_clarabel

    assert_no_clarabel()
    with TemporaryDirectory(dir=run.OUT) as directory:
        snapshot = Path(directory)
        for path in run.ARCHIVES.rglob("*.json.gz"):
            if not path.is_file() or path.is_symlink():
                raise ValueError("invalid proof archive")
            target = snapshot / path.relative_to(run.ARCHIVES)
            target.parent.mkdir(parents=True, exist_ok=True)
            os.link(path, target)
        for path in run.ARCHIVES.glob("*.state.gz"):
            stem = path.name.removesuffix(".state.gz")
            ordered = snapshot / f"{stem}.ordered.json.gz"
            if ordered.exists() and run.read_archive(ordered)["empty"] is True:
                continue
            if stem.isdecimal() and not any((snapshot / p.name).is_file()
                    for p in (*run.base.exclusion_paths(run.ARCHIVES, int(stem)),
                              run.ARCHIVES / f"{stem}.fragment.json.gz",
                              run.ARCHIVES / f"{stem}.contracted.json.gz",
                              run.ARCHIVES / f"{stem}.secondary.json.gz",
                              run.ARCHIVES / f"{stem}.symmetric.json.gz")):
                os.link(path, snapshot / f"prefix_{stem}.json.gz")
        checkpoint = run.ARCHIVES / "candidate.state.gz"
        if not (snapshot / run.CAND.name).exists() and checkpoint.exists():
            os.link(checkpoint, snapshot / "candidate_prefix.json.gz")
        if args.partial:
            for folder in sorted(run.OUT.glob("secondary_*")):
                number = folder.name.removeprefix("secondary_")
                if not folder.is_dir() or not number.isdecimal() or not (folder/"context.gz").is_file():
                    continue
                final_names = [p.name for p in run.base.exclusion_paths(snapshot,int(number))]
                final_names.extend(f"{number}.{kind}.json.gz" for kind in
                                   ("secondary","symmetric","contracted","fragment"))
                if any((snapshot/name).exists() for name in final_names):
                    continue
                ordered = snapshot/f"{number}.ordered.json.gz"
                if ordered.exists() and run.read_archive(ordered)["empty"] is True:
                    continue
                # Each journal record is installed atomically after its parent.
                # Reading parents first also admits a consistent partial prefix.
                nodes = {}
                for p in sorted(folder.glob("r*.gz"),key=lambda p:(p.stem.count("_"),p.stem)):
                    if p.stem!="r" and not p.stem.startswith("r_"):
                        continue
                    with run.gzip.open(p,"rt") as stream:
                        nodes[p.stem]=stream.read()
                run.write_archive(snapshot/f"{number}.secondary_prefix.json.gz",
                    dict(context=run.read_archive(folder/"context.gz"),node_encoding="json",nodes=nodes),
                    compression=3)
        run.ARCHIVES = snapshot
        run.SETUP, run.BALL, run.CAND = (snapshot / p.name for p in (run.SETUP, run.BALL, run.CAND))
        replay_snapshot(args, started, run, master, assert_no_clarabel)


def replay_snapshot(args, started, run, master, assert_no_clarabel):
    base, pot = run.base, run.POT
    require, loc = base.require, base.localization
    prefix = subprocess.run([sys.executable, "-B", "-S", str(HERE / "verify_morse_base.py"),
                             "--replay-child", "--prefix", "3", "6"], capture_output=True, text=True)
    if prefix.returncode:
        raise RuntimeError(prefix.stderr or "base prefix replay failed")
    derived = json.loads(prefix.stdout.splitlines()[-1])
    require(derived == {str(i): str(run.LOWER[i]) for i in (5,6)}, "base floors differ")
    case = run.read_archive(run.SETUP)
    upper, mask = F(case["U"]), case["weak_mask"]
    inst = run.instance(case)
    require((case["n"], case["rho"], F(case["tau"])) == (7, 3, F(2, 5))
            and case["prior_lower_bounds"] == {str(k): str(v) for k, v in run.LOWER.items()},
            "invalid problem premises")
    points = case["witness"]
    require(len(points) == 7 and all(len(p) == 3 for p in points), "invalid witness dimensions")
    energy = loc.certify_witness(points, pot, upper)
    require(str(energy.bounds()[1]) == case["witness_energy_upper"]
            and base.witness_mask(points, pot, run.TAU) == mask
            and base.census.canonical(7, mask)[0] == mask, "invalid witness graph or ceiling")
    require(pot._radial_energy(base.Interval.rational(0)).bounds()[0]-20 > upper,
            "collision not excluded")
    sep = base.read_separation(case["separation"])
    run.separation.replay_separation(3, 7, pot, upper, run.LOWER, run.TAU, sep)
    require(sep.excludes_short_weak_edges, "short-root branch is open")
    limit = base.weak_edge_limit(7, upper, run.TAU)
    graphs = base.census.burnside_census(7, limit)
    require(case["max_weak_edges"] == limit and case["census"] == [list(g) for g in graphs],
            "census differs")
    mass = base.census.verify_census(7, limit, graphs)
    survivors, deleted = base.census.filter_by_deletion(7, graphs, run.TAU, upper, run.LOWER)
    require(case["deletions"] == base.deletion_json(deleted) and mask in {g.mask for g in survivors},
            "deletion result differs")
    callbacks = {run.SETUP.name: lambda path, audit: dict(burnside_mass=list(mass))}
    aux_file = run.ARCHIVES / "auxiliary.json.gz"
    def aux(path, audit):
        row = run.read_archive(path)
        rlo = F(row["initial_radius"])
        require(0 < rlo < F(row["target"]) < 1 and F(row["target"]) > sep.short_root_upper
                and pot._radial_energy(base.Interval.rational(rlo)).bounds()[0]
                > run.separation.star_budget(7, upper, run.LOWER[6]), "invalid initial radius")
        require(run.auxiliary_comparison(rlo, sep.diameter, upper) == row, "auxiliary cover differs")
        return pressure_auxiliary(run, row, upper)
    callbacks[aux_file.name] = aux
    ball = run.read_archive(run.BALL)
    root = run.candidate_root(case)
    _, refs, local = loc._root_references(root, ball, pot)
    require(len(refs) == 1 and ball["bits"] == 160, "invalid rigidity reference")
    gauge, _, critical, _ = local
    actions = loc._ordered_actions(replace(root, order=()), pot, local)
    require(base.census.canonical(7, mask)[1] == 20*len(actions), "unexpected stationary symmetry")
    legacy.verify_shape(7, legacy.shell_graph(loc._q(gauge.points(critical)), base.census.edges(7)), require)
    stationary_energy = base.critical_energy(ball["krawczyk"], pot).bounds()
    require(stationary_energy[1] < upper and ball["krawczyk"]["energy_upper"] == str(stationary_energy[1]),
            "local energy does not match the certified sublevel")
    callbacks[run.BALL.name] = lambda path, audit: dict(point_group="D5h", R_max=ball["R_max"])
    table = run.ARCHIVES / "subclusters.json.gz"
    records = run.read_archive(table) if table.is_file() else []
    if table.is_file():
        def fragments(path, audit):
            require([(r["n"], r["mask"]) for r in records] == run.fragment_keys(case),
                    "induced table coverage differs")
            improved = 0
            for row in records:
                n, graph = row["n"], row["mask"]
                floor = max(run.LOWER[n], -math.comb(n, 2)+(1-run.TAU)*graph.bit_count())
                if row["proof"] is not None:
                    model = run.fragment_model(inst, n, graph)
                    value = base.sdp.replay_certificate(model, row["proof"])
                    floor = None if row["proof"]["farkas"] else max(floor, base.round_down(value))
                    audit(model)
                    improved += 1
                require(row["lower"] == (None if floor is None else str(floor)), "invalid fragment floor")
            return dict(fragments=len(records), with_dual=improved)
        callbacks[table.name] = fragments
    supports = {}
    empty_masks = set()
    ordered_supports = {}
    for graph, _ in survivors:
        path = run.contraction_path(graph)
        if path.exists():
            require(table.is_file(), "contraction has no fragment bounds")
            data = run.read_archive(path)
            tight, empty = replay_contraction(run, case, graph, data, records, None)
            supports[graph] = tight
            if empty:
                empty_masks.add(graph)
            def contraction(p, audit, g=graph):
                certificate = run.read_archive(p)
                # All duals have already been replayed. Audit each distinct model once.
                start = certificate.get("refined_from", len(certificate["history"]))
                points = tuple(tuple(map(F, p)) for p in case["witness"])
                for i, box in enumerate(supports[g][:-1]):
                    audit(run.contraction_model(inst, g, box, records, points if i >= start else None))
                return dict(rounds=len(certificate["history"]), empty=g in empty_masks)
            callbacks[path.name] = contraction
    require(mask not in empty_masks, "contraction removed the certified witness")
    missing, checked, exclusion_prefixes, secondary_prefixes = [], [], {}, {}
    for graph, _ in survivors:
        if graph == mask:
            continue
        ordered = run.ARCHIVES / f"{graph}.ordered.json.gz"
        if ordered.exists():
            ordered_supports[graph] = replay_ordered(run, inst, graph, run.read_archive(ordered),
                                                      supports[graph], records)
            def ordered_proof(path, audit, g=graph):
                boxes = ordered_supports[g]
                order = base.SearchState.start(inst,g).order
                for box in boxes[:-1]:
                    audit(run.ordered_model(inst,g,box,order,records))
                return dict(rounds=len(boxes)-1,empty=boxes[-1] is None)
            callbacks[ordered.name] = ordered_proof
            if ordered_supports[graph][-1] is None:
                checked.append(graph)
                continue
        paths = [p for p in base.exclusion_paths(run.ARCHIVES, graph) if p.exists()]
        extra = run.ARCHIVES / f"{graph}.fragment.json.gz"
        if extra.exists():
            paths.append(extra)
        contracted = run.ARCHIVES / f"{graph}.contracted.json.gz"
        if contracted.exists():
            paths.append(contracted)
        secondary = run.ARCHIVES / f"{graph}.secondary.json.gz"
        if secondary.exists():
            paths.append(secondary)
        symmetric = run.ARCHIVES / f"{graph}.symmetric.json.gz"
        if symmetric.exists():
            paths.append(symmetric)
        if not paths and graph in empty_masks:
            checked.append(graph)
            continue
        if not paths:
            missing.append(graph)
            secondary_prefix = run.ARCHIVES / f"{graph}.secondary_prefix.json.gz"
            if secondary_prefix.exists():
                def secondary_progress(p,audit,g=graph):
                    result = replay_secondary(run,inst,g,p,ordered_supports.get(g,()),records,audit,
                                              supports[g],partial_tree=True)
                    secondary_prefixes[str(g)]=result
                    return result
                callbacks[secondary_prefix.name]=secondary_progress
            checkpoint = run.ARCHIVES / f"prefix_{graph}.json.gz"
            if checkpoint.is_file():
                def exclusion_prefix(path, audit, g=graph):
                    result = verify_exclusion_prefix(run, inst, g, path, audit,
                        supports.get(g, (base.sdp.initial_box(inst, g),)), records, ordered_supports.get(g, ()))
                    exclusion_prefixes[str(g)] = result
                    return result
                callbacks[checkpoint.name] = exclusion_prefix
            continue
        require(len(paths) == 1, "duplicate exclusion archive")
        path = paths[0]
        if path == symmetric:
            def symmetric_exclusion(p,audit,g=graph):
                row = run.read_archive(p)
                if g!=0:
                    return replay_colored(run,inst,g,row,supports[g])
                lower = run.moment_exclusion_floor(inst,row)
                require(str(lower)==row["floor"] and lower>upper,"symmetric moment bound does not exclude")
                return dict(nodes=1,energy_lower=str(base.round_down(lower)))
            callbacks[path.name]=symmetric_exclusion
        elif path == secondary:
            callbacks[path.name] = lambda p,audit,g=graph: replay_secondary(
                run,inst,g,p,ordered_supports.get(g,()),records,audit,supports[g])
        elif path == contracted:
            def contracted_tree(p, audit, g=graph):
                result = verify_exclusion_prefix(run, inst, g, p, audit,
                    supports.get(g, (base.sdp.initial_box(inst, g),)), records, ordered_supports.get(g, ()))
                require(result["open_leaves"] == 0, "open contracted exclusion tree")
                return result
            callbacks[path.name] = contracted_tree
        elif path == extra:
            def fragment_exclusion(p, audit, g=graph):
                require(table.is_file(), "fragment exclusion has no table")
                data = run.read_archive(p)
                model = run.strengthened_model(inst, g, records, data["cuts"])
                value = base.sdp.replay_certificate(model, data["proof"])
                require(data["proof"]["farkas"] or value > upper, "fragment root remains open")
                audit(model)
                return dict(nodes=1)
            callbacks[path.name] = fragment_exclusion
        elif ".force." in path.name:
            callbacks[path.name] = lambda p, audit, g=graph: legacy.replay_force_exclusion(
                p, inst, g, audit, run.LOWER)
        elif ".moment." in path.name:
            callbacks[path.name] = lambda p, audit, g=graph: legacy.replay_moment_exclusion(p, inst, g)
        else:
            callbacks[path.name] = master.exclusion_archive_replay(inst, graph)
        checked.append(graph)
    localization = dict(leaves=0, localized_leaves=0, open_leaves=1)
    if run.CAND.exists():
        def candidate(path, audit):
            tree = legacy.read_packed_localization(path)
            require(tree["rigidity"] == ball, "localization rigidity mismatch")
            result = loc.verify_localization_tree(
                root, pot, tree, force_rows=base.sdp, model_for_box=base.localization_model,
                replay=partial(candidate_dual, run, supports=supports.get(mask, ()),
                               fragments=records, ref=refs[0], audit=audit))
            require(result.reference_orbits_ordered == 1 and result.localized_leaves > 0,
                    "candidate tree lacks a unique localized orbit")
            localization.update(leaves=result.localized_leaves+result.excluded_leaves,
                                localized_leaves=result.localized_leaves, open_leaves=0)
            return dict(localization)
        callbacks[run.CAND.name] = candidate
    else:
        checkpoint = run.ARCHIVES / "candidate_prefix.json.gz"
        if checkpoint.exists():
            def candidate_prefix(path, audit):
                localization.update(verify_candidate_prefix(run, case, ball, path, supports.get(mask, ()),
                                                            records, audit))
                return dict(localization)
            callbacks[checkpoint.name] = candidate_prefix
    complete = not missing and run.CAND.is_file()
    require(args.partial or complete, f"open noncandidate masks {missing}; candidate complete={run.CAND.is_file()}")
    manifest = run.OUT / ("sha256_manifest.json" if complete else "partial_sha256_manifest.json")
    with TemporaryDirectory(dir=run.OUT) as stage:
        stage = Path(stage)
        supplied = stage / manifest.name if args.seal else manifest
        if args.seal:
            master.write_manifest(run.ARCHIVES, supplied)
        hashes = master.verify_manifest(run.ARCHIVES, supplied)
        require(set(hashes) == set(callbacks), "unexpected archives")
        report = master.verify_all(run.ARCHIVES, supplied, callbacks, ((pot, 3),))
        require(master.verify_manifest(run.ARCHIVES, supplied) == hashes, "inventory changed during replay")
        if args.seal:
            if complete and manifest.exists():
                require(master.verify_manifest(run.ARCHIVES, manifest) == hashes, "previous seal differs")
            else:
                os.replace(supplied, manifest)
        assert_no_clarabel()
        report.update(status="verified" if complete else "partial", tau=str(run.TAU),
                      U_7=str(upper), r_min=str(sep.r_min), D_7=str(sep.diameter),
                      R_max=ball["R_max"], witness_mask=mask, replayed_base_bounds=derived,
                      deletion_average_L7=str(F(7, 5)*run.LOWER[6]),
                      stationary_energy_enclosure=list(map(str, stationary_energy)),
                      stationary_energy_floor=str(base.round_down(stationary_energy[0])), reference_orbits_ordered=len(refs),
                      raw_graphs=len(graphs), deletion_exclusions=len(deleted), survivors=len(survivors),
                      excluded_non_candidate=len(checked), open_non_candidate=missing,
                      exclusion_prefixes=exclusion_prefixes, secondary_prefixes=secondary_prefixes,
                      open_exclusion_boxes=sum(exclusion_prefixes.get(str(g), {"open_leaves": 1})["open_leaves"]
                                               for g in missing),
                      localization=localization, uniqueness_proved=complete,
                      L_7_proved=str(base.round_down(stationary_energy[0])) if complete else None, math_exp_calls=0, wall_time=monotonic()-started,
                      peak_rss_kib=max(getrusage(RUSAGE_SELF).ru_maxrss, getrusage(RUSAGE_CHILDREN).ru_maxrss))
        output = stage / "master_morse7_rho3_report.json"
        output.write_text(json.dumps(report, sort_keys=True, indent=2)+"\n")
        os.replace(output, run.OUT / output.name)
    print(json.dumps({k: report[k] for k in ("status", "U_7", "r_min", "D_7", "R_max", "L_7_proved",
                    "excluded_non_candidate", "open_non_candidate", "localization", "sha256_verified",
                    "clarabel_imported", "total_failures", "wall_time", "peak_rss_kib")}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--partial", action="store_true", help="also admit a progress report with open graphs")
    parser.add_argument("--seal", action="store_true", help="compute manifest and replay its entire inventory")
    parser.add_argument("--child", action="store_true", help=argparse.SUPPRESS)
    opts = parser.parse_args()
    if opts.child:
        if not sys.flags.no_site or not sys.dont_write_bytecode:
            raise RuntimeError("exact replay requires -B -S")
        replay(opts)
    else:
        subprocess.run([sys.executable, "-B", "-S", str(Path(__file__).resolve()), "--child", *sys.argv[1:]],
                       env=os.environ | legacy.THREADS, check=True)
