"""Replay the six Morse base cases in a fresh solver-free Python process."""

import argparse
from collections import Counter
import gzip
import json
import math
import os
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

THREADS = {name: "1" for name in
           ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS")}


class NoClarabel:
    """Block the numerical solver before importing the core package itself."""

    def find_spec(self, fullname, path=None, target=None):
        if fullname.partition(".")[0] == "clarabel":
            raise ImportError("exact replay does not permit Clarabel")


def forbid_exp(*args, **kwargs):
    raise RuntimeError("exact replay requires directed Interval.exp")


def shell_graph(distances, edges):
    """Color each pair by overlapping certified distance intervals."""
    shells = []
    for interval, edge in sorted(zip(distances, edges, strict=True), key=lambda entry: entry[0].lo):
        if shells and interval.lo <= shells[-1][0]:
            hi, pairs = shells[-1]
            pairs.append(edge)
            shells[-1] = max(hi, interval.hi), pairs
        else:
            shells.append((interval.hi, [edge]))
    return sorted((pairs for _, pairs in shells), key=len)


def verify_shape(n, shells, require):
    """Identify the shell-colored graph whose order equals the isometry group."""
    counts = sorted(map(len, shells))
    if n == 6:
        require(counts == [3, 12] and len({v for edge in shells[0] for v in edge}) == 6,
                "octahedral distance shells do not have a perfect matching")
        return
    ring_size = n - 2
    groups = [1, 3, 6] if n == 5 else [1, 5, 5, 10]
    require(counts == groups, "unexpected bipyramid shell sizes")
    apexes = set(shells[0][0])
    ring = set(range(n)) - apexes
    require(all(len(apexes.intersection(edge)) == 1 for edge in shells[-1]),
            "bipyramid spoke shell mixes ring and axial edges")
    for shell in shells[1:-1]:
        degree = Counter(vertex for edge in shell for vertex in edge)
        require(degree == dict.fromkeys(ring, 2) and len(shell) == ring_size,
                "bipyramid equatorial shell is not a cycle")


def replay_force_exclusion(path, instance, mask, audit, lower=None, short_cut=None):
    from fractions import Fraction as F
    from run_morse_base import (
        branch, exclusion_support, force_model, require, sdp, with_morse_lift_rows, with_pair_moment_rows,
    )
    from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import CertArchiveSpec, CertNode

    counts = Counter()
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        header = json.loads(stream.readline())
        archive = CertArchiveSpec.from_json(header["archive"])
        require(branch._read_instance(header["instance"]) == instance and header["mask"] == mask
                and archive.kind == "exclusion" and archive.version == 1 and archive.root == 0
                and not archive.manifest, "incorrect exclusion archive header")
        order = tuple(map(tuple, header["order"]))
        sdp.check_order(instance.n, mask, order)
        pending = [(0, sdp.initial_box(instance, mask))]
        visited = set()
        for line in stream:
            record = json.loads(line)
            node = CertNode.from_json(record["node"])
            require(bool(pending), "unexpected trailing exclusion records")
            expected, box = pending.pop()
            require(node.node_id == expected and expected not in visited
                    and 0 <= expected < archive.node_count, "incorrect exclusion node index")
            visited.add(expected)
            counts[node.kind] += 1
            if node.kind == "split":
                require(node.children[1] > node.children[0] > expected
                        and node.certificate is None and 0 <= node.split_edge < len(box),
                        "incorrect exclusion split")
                children = branch._children(box, node.split_edge, node.split_value)
                pending.extend(reversed(tuple(zip(node.children, children, strict=True))))
            elif node.kind == "order_infeasible":
                if record.get("geometry_infeasible") is True:
                    prior = lower if record.get("inductive_support") is True else None
                    require(record.get("inductive_support") is not True or prior is not None,
                            "missing proved subcluster bounds")
                    declared = F(record["certified_r_min"]) if "certified_r_min" in record else None
                    require(declared is None or declared == short_cut, "missing verified stronger separation")
                    support = exclusion_support(instance, mask, box, order,
                                                rank=record.get("rank_geometry") is True, prior=prior,
                                                short_cut=declared, radon=record.get("radon_geometry") is True)
                    valid = support is None
                    counts["geometry_leaves"] += 1
                else:
                    valid = branch._invalid_order(box, order)
                require(valid and node.certificate is None,
                        "box remains compatible with its order")
            else:
                require(node.kind in ("dual", "farkas") and node.certificate == str(expected),
                        "incorrect dual receipt reference")
                opts = record["model"]
                base_keys = {"sdp", "order_rlt", "rank_cuts"}
                require(type(opts["sdp"]) is bool and type(opts["order_rlt"]) is bool,
                        "invalid exclusion model flags")
                if "force_rows" in opts:
                    keys = base_keys | {"force_rows"}
                    prior = None
                    if opts.get("contract_geometry") is True:
                        keys.add("contract_geometry")
                        if opts.get("rank_geometry") is True:
                            keys.add("rank_geometry")
                        if opts.get("radon_geometry") is True:
                            keys.add("radon_geometry")
                        if opts.get("inductive_support") is True:
                            keys.add("inductive_support")
                            require(lower is not None, "missing proved subcluster bounds")
                            prior = lower
                        declared = None
                        if "certified_r_min" in opts:
                            keys.add("certified_r_min")
                            declared = F(opts["certified_r_min"])
                            require(declared == short_cut, "missing verified stronger separation")
                        box = exclusion_support(instance, mask, box, order,
                                                rank=opts.get("rank_geometry") is True, prior=prior,
                                                short_cut=declared, radon=opts.get("radon_geometry") is True)
                        require(box is not None, "force dual has empty contracted support")
                    integrated_pairs = opts.get("integrated_pairs") is True
                    if integrated_pairs:
                        keys.add("integrated_pairs")
                    pair_supports = opts.get("pair_moment_support")
                    if pair_supports is not None:
                        keys.add("pair_moment_support")
                    hull_supports = opts.get("morse_lift_support")
                    if hull_supports is not None:
                        keys.add("morse_lift_support")
                    require(set(opts) == keys
                            and all(opts[key] is True for key in ("force_rows", "sdp", "order_rlt")),
                            "invalid force-balance exclusion model")
                    model = force_model(instance, mask, box, order, opts["rank_cuts"], prior,
                                        integrated_pairs=integrated_pairs)
                    if pair_supports is not None:
                        model = with_pair_moment_rows(model, pair_supports)
                    if hull_supports is not None:
                        model = with_morse_lift_rows(model, hull_supports)
                    counts["force_leaves"] += 1
                else:
                    require(set(opts) == base_keys, "unexpected exclusion model options")
                    model = sdp.make_model(instance, mask, box, is_stationary=True,
                                           order=order, **opts)
                receipt = record["certificate"]
                require(receipt["farkas"] is (node.kind == "farkas"), "dual receipt has wrong mode")
                bound = sdp.replay_certificate(model, receipt)
                require(node.kind == "farkas" or bound > instance.U, "dual energy bound is too low")
                if audit is not None:
                    audit(model)
        require(not pending and len(visited) == archive.node_count
                and counts["force_leaves"] + counts["geometry_leaves"] > 0,
                "incomplete force-balance exclusion archive")
    return dict(counts, nodes=len(visited), failures=0)


def replay_moment_exclusion(path, instance, mask):
    from fractions import Fraction as F
    from run_morse_base import branch, moment_exclusion_bound, require
    from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import CertArchiveSpec, CertNode

    with gzip.open(path, "rt", encoding="utf-8") as source:
        record = json.load(source)
    archive = CertArchiveSpec.from_json(record["archive"])
    require(archive == CertArchiveSpec("exclusion", 0, 1)
            and CertNode.from_json(record["node"]) == CertNode(0, "dual", certificate="0")
            and branch._read_instance(record["instance"]) == instance and record["mask"] == mask,
            "incorrect scalar moment exclusion archive")
    lower = moment_exclusion_bound(instance, mask, record["receipt"])
    require(lower == F(record["lower"]) and lower > instance.U,
            "scalar moment exclusion bound differs from replay")
    return {"nodes": 1, "moment_leaves": 1, "proved_lower": str(lower), "failures": 0}


def read_packed_localization(path):
    from run_morse_base import PackedReceipts, require
    from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import CertArchiveSpec

    with gzip.open(path, "rt", encoding="utf-8") as stream:
        tree = json.loads(stream.readline())
        archive = CertArchiveSpec.from_json(tree["archive"])
        require(archive.kind == "localization" and archive.node_count > 0,
                "invalid localization archive")
        nodes, receipts = [], {}
        for line in stream:
            require(len(nodes) < archive.node_count, "extra localization archive record")
            record = json.loads(line)
            node = record["node"]
            key = node.get("certificate")
            if key is None:
                require("receipt" not in record, "unexpected localization receipt")
            else:
                require(key not in receipts and "receipt" in record, "duplicate or missing receipt")
                receipts[key] = json.dumps(record["receipt"], separators=(",", ":"))
            nodes.append(node)
    require(len(nodes) == archive.node_count, "incomplete localization archive")
    return dict(tree, nodes=nodes, receipts=PackedReceipts(receipts))


def replay(seal, prefix):
    started = monotonic()
    sys.meta_path.insert(0, NoClarabel())
    math.exp = forbid_exp
    sys.path.insert(0, str(Path(__file__).resolve().parent))

    from dataclasses import replace
    from fractions import Fraction as F

    from run_morse_base import (
        POINT_GROUPS, RESULTS, RHOS, SCALE, SIZES, START_BOUNDS,
        InstanceSpec, Interval, MorseSpec, candidate_root, case_path, check_candidate_dual,
        census, critical_energy, deletion_json, localization, localization_model,
        read_separation, require, round_down, sdp, weak_edge_limit, witness_mask,
    )
    from Conjectures.MorseAnd2DLJ.m8_engine.core.master_verify import (
        exclusion_archive_replay, verify_all, write_manifest,
    )
    from Conjectures.MorseAnd2DLJ.m8_engine.core.branch_and_bound import verify_exclusion_tree
    from Conjectures.MorseAnd2DLJ.m8_engine.core.schema import assert_no_clarabel
    from Conjectures.MorseAnd2DLJ.m8_engine.core.separation import replay_separation

    assert_no_clarabel()
    derived = {rho: START_BOUNDS.copy() for rho in RHOS}
    reports = {}
    callbacks = {}
    group_orders = {5: 12, 6: 48, 7: 20}

    def register_case(rho, n):
        directory = case_path(rho, n)
        candidate = directory / "candidate.json.gz"
        with gzip.open(candidate, "rt", encoding="utf-8") as stream:
            row = json.loads(stream.readline())["base_case"]
        exclusion_paths = [path for path in directory.glob("*.json.gz") if path != candidate]
        other_paths = {int(path.name.removesuffix(".json.gz").removesuffix(".force").removesuffix(".moment")): path
                       for path in exclusion_paths}
        require(len(other_paths) == len(exclusion_paths), "duplicate weak graph archives")
        require((row["rho"], row["n"]) == (rho, n), "case does not match its ladder position")
        potential = MorseSpec(rho)
        upper, tau = F(row["U"]), F(row["tau"])
        require(tau == F(1, 5) or ((rho, n) == (3, 7) and tau == F(7, 20)),
                "unexpected weak-edge threshold")
        mask = row["weak_mask"]
        separation = read_separation(row["separation"])
        instance = InstanceSpec(3, n, "morse", F(rho), upper, tau,
                                separation.r_min, separation.diameter, True)
        checked = set()
        census_details = None
        short_cut = None

        def replay_hypotheses():
            nonlocal census_details, short_cut
            if census_details is not None:
                return
            lower = derived[rho]
            require(row["prior_lower_bounds"] == {str(k): str(v) for k, v in lower.items()}
                    and set(lower) == set(range(2, n)), "missing proved inductive bound")
            points = row["witness"]
            require(len(points) == n and all(len(point) == 3 for point in points),
                    "incorrect witness dimension")
            witness = localization.certify_witness(points, potential, upper)
            w_lo, w_hi = witness.bounds()
            require(row["witness_energy_upper"] == str(w_hi) and w_hi < upper
                    and upper - w_lo <= F(1, SCALE), "witness threshold or enclosure differs")
            require(witness_mask(points, potential, tau) == mask
                    and census.canonical(n, mask)[0] == mask, "incorrect candidate graph")
            # The diameter proof bounds the whole sublevel. The pair potential
            # extends continuously to collisions, which this budget excludes.
            collision = potential._radial_energy(Interval.rational(0)).bounds()[0]
            require(collision - (math.comb(n, 2) - 1) > upper, "collision budget is insufficient")
            replay_separation(3, n, potential, upper, lower, tau, separation)
            require(separation.excludes_short_weak_edges, "short-root separation is open")
            if "support_separation" in row:
                aux_tau, aux_record = row["support_separation"]
                aux = read_separation(aux_record)
                replay_separation(3, n, potential, upper, lower, F(aux_tau), aux)
                require(separation.r_min < aux.r_min < separation.diameter,
                        "invalid stronger separation support")
                short_cut = aux.r_min
            limit = weak_edge_limit(n, upper, tau)
            require(row["max_weak_edges"] == limit, "incorrect weak graph cap")
            graphs = tuple(census.Graph(*entry) for entry in row["census"])
            mass = census.verify_census(n, limit, graphs)
            survivors, deletions = census.filter_by_deletion(n, graphs, tau, upper, lower)
            require(row["deletions"] == deletion_json(deletions), "deletion proof differs from replay")
            require({graph.mask for graph in survivors} == {mask, *other_paths} and mask not in other_paths,
                    "non-candidate graph certificates do not cover the census")
            census_details = {
                "burnside_mass": list(mass), "census_graphs": len(graphs),
                "deletion_exclusions": len(deletions), "surviving_graphs": len(survivors),
            }

        def replay_exclusion(weak_mask):
            kernel = exclusion_archive_replay(instance, weak_mask)

            def check(path, audit):
                replay_hypotheses()
                if path.name.endswith(".force.json.gz"):
                    record = replay_force_exclusion(path, instance, weak_mask, audit, derived[rho],
                                                    short_cut)
                elif path.name.endswith(".moment.json.gz"):
                    record = replay_moment_exclusion(path, instance, weak_mask)
                else:
                    record = (verify_exclusion_tree(path, instance, weak_mask) if audit is None
                              else kernel(path, audit))
                checked.add(weak_mask)
                return record

            return check

        def replay_candidate(path, audit):
            replay_hypotheses()
            require(checked == set(other_paths), "missing non-candidate tree replay")
            tree = read_packed_localization(path)
            require(tree["base_case"] == row, "candidate header changed")
            candidate_instance = instance
            if "candidate_separation" in row:
                auxiliary_tau, auxiliary = row["candidate_separation"]
                auxiliary = read_separation(auxiliary)
                replay_separation(3, n, potential, upper, derived[rho], F(auxiliary_tau), auxiliary)
                require(auxiliary.r_min >= separation.r_min, "candidate separation is weaker")
                candidate_instance = replace(instance, r_min=auxiliary.r_min)
            root = candidate_root(candidate_instance, mask)
            if "candidate_order" in row:
                root = replace(root, order=tuple(map(tuple, row["candidate_order"])))

            def exact_dual(kind, objective, receipt):
                return check_candidate_dual(
                    kind, objective, receipt, derived[rho][n - 1], replay=True, audit=audit,
                    lower=derived[rho], short_cut=short_cut)

            summary = localization.verify_localization_tree(
                root, potential, tree, force_rows=sdp, model_for_box=localization_model,
                replay=exact_dual,
            )
            require(summary.rigidity is not None and summary.localized_leaves > 0,
                    "candidate tree does not localize a stationary point")
            local = tree["rigidity"]["krawczyk"]
            krawczyk_replay = localization._replay_krawczyk(local, potential)
            actions = localization._ordered_actions(replace(root, order=()), potential, krawczyk_replay)
            graph_order = census.canonical(n, mask)[1]
            require(graph_order == group_orders[n] * len(actions), "unexpected exact symmetry order")
            gauge, _, critical, _ = krawczyk_replay
            shells = shell_graph(localization._q(gauge.points(critical)), census.edges(n))
            verify_shape(n, shells, require)
            lo, hi = critical_energy(local, potential).bounds()
            require(str(hi) == local["energy_upper"] and hi < upper,
                    "stationary energy enclosure differs")
            lower = round_down(lo)
            require(row["L"] == str(lower), "global lower bound differs from the exact enclosure")
            derived[rho][n] = lower
            result = {
                "rho": rho, "n": n, "point_group": POINT_GROUPS[n], "symmetry_order": group_orders[n],
                "U": str(upper), "L": str(lower), "minimizer_energy": [str(lo), str(hi)],
                "tau": str(tau), "r_min": str(separation.r_min),
                "short_root_upper": str(separation.short_root_upper),
                "diameter": str(separation.diameter), "separation_tier": separation.tier,
                "candidate_r_min": str(candidate_instance.r_min),
                "certified_support_r_min": str(short_cut or separation.r_min),
                "weak_mask": mask, **census_details,
                "reference_orbits_ordered": summary.reference_orbits_ordered,
                "excluded_graphs_by_tree": len(checked), "remaining_non_candidate": 0,
                "localization_nodes": len(tree["nodes"]),
                "localized_leaves": summary.localized_leaves, "excluded_leaves": summary.excluded_leaves,
                "open_leaves": 0, "uniqueness_proved": True, "failures": 0,
            }
            reports[rho, n] = result
            print(f"M{n}({rho}) verified: L={lower}, {len(tree['nodes'])} localization nodes",
                  flush=True)
            return result

        for mask_to_exclude, path in other_paths.items():
            callbacks[path.relative_to(RESULTS).as_posix()] = replay_exclusion(mask_to_exclude)
        callbacks[candidate.relative_to(RESULTS).as_posix()] = replay_candidate

    cases = [(rho, n) for rho in RHOS for n in SIZES]
    if prefix:
        rho, through = prefix
        require(rho in RHOS and through in SIZES, "invalid replay prefix")
        cases = [(rho, n) for n in SIZES if n <= through]
    for rho, n in cases:
        register_case(rho, n)
    if prefix:
        # Construction can reuse a completed induction prefix before the
        # final manifest and pressure audits are available.
        for name, callback in sorted(callbacks.items()):
            callback(RESULTS / name, None)
        assert_no_clarabel()
        print(json.dumps({str(n): str(derived[rho][n]) for _, n in cases}), flush=True)
        return
    manifest = RESULTS / "sha256_manifest.json"
    if seal:
        require(not manifest.exists(), "certificate archive already sealed")
    with TemporaryDirectory(dir=RESULTS) as stage:
        staged = Path(stage)
        supplied = staged / manifest.name if seal else manifest
        if seal:
            write_manifest(RESULTS, supplied)
        print(f"Replaying {len(callbacks)} archives and exact soundness checks", flush=True)
        report = verify_all(RESULTS, supplied, callbacks, ((MorseSpec(rho), 3) for rho in RHOS))
        require(set(reports) == {(rho, n) for rho in RHOS for n in SIZES},
                "incomplete base ladder replay")
        assert_no_clarabel()
        report.update(
            status="verified", wall_time=monotonic() - started,
            math_exp_calls=0,
            peak_rss_kib=getrusage(RUSAGE_SELF).ru_maxrss,
            clusters=[reports[rho, n] for rho in RHOS for n in SIZES],
            lower_bounds={str(rho): {str(n): str(derived[rho][n]) for n in SIZES} for rho in RHOS},
        )
        output = staged / "master_morse_base_report.json"
        output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        if seal:
            os.link(supplied, manifest)
        os.replace(output, RESULTS / output.name)
    print(json.dumps({key: report[key] for key in (
        "status", "archive_count", "clarabel_imported", "total_failures",
        "wall_time", "peak_rss_kib", "lower_bounds",
    )}, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seal", action="store_true", help="seal a newly constructed complete inventory")
    parser.add_argument("--replay-child", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--prefix", nargs=2, type=int, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.seal and args.prefix:
        parser.error("cannot seal a partial ladder")
    if args.replay_child:
        replay(args.seal, args.prefix)
        return
    command = [sys.executable, "-B", str(Path(__file__).resolve()), "--replay-child"]
    if args.seal:
        command.append("--seal")
    if args.prefix:
        command.extend(("--prefix", *map(str, args.prefix)))
    subprocess.run(command, env=os.environ | THREADS, check=True)


if __name__ == "__main__":
    main()
