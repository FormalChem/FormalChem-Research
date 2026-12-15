"""Construct and replay the inductive LJ4–LJ7 proof certificates."""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from contextlib import nullcontext
from fractions import Fraction as F
from itertools import permutations
import json
from math import comb
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from .verify_lj2d_4_7 import (
    BASE_LOWER, FILTERED_COUNTS, MANIFEST, RESULTS, TAU, candidate_root, candidate_support,
    census_record, certificate_inventory, configure_process, exclusion_support, hash_inventory,
    read_json, require, rounded_lower, separation_record, stationary_energy, unpack_separation,
    witness_mask, write_json,
)
from ..core import relaxation_sdp as sdp
from ..core.branch_and_bound import SearchState, branch_and_bound, write_exclusion_tree
from ..core.census import burnside_census, canonical, edges
from ..core.localization import (
    certify_krawczyk, certify_rigidity_ball, certify_witness,
    localize_candidate_graph, read_localization_tree, write_localization_tree,
)
from ..core.potentials import LJSpec
from ..core.schema import InstanceSpec
from ..core.separation import prove_separation

VERIFIER = __package__ + ".verify_lj2d_4_7"
SURVEY = RESULTS.parent.parent / "recon" / "landscape_survey.json"


def canonical_witness(points, potential):
    mask = witness_mask(points, potential)
    n = len(points)
    candidate = canonical(n, mask)[0]
    pairs = edges(n)
    weak = {pair for e, pair in enumerate(pairs) if mask >> e & 1}
    for order in permutations(range(n)):
        relabeled = sum(1 << e for e, (i, j) in enumerate(pairs)
                        if tuple(sorted((order[i], order[j]))) in weak)
        if relabeled == candidate:
            return candidate, tuple(points[i] for i in order)
    raise RuntimeError("canonical candidate relabeling is absent")


def write_archive(path, write):
    with TemporaryDirectory(dir=path.parent) as staging:
        ready = Path(staging) / path.name
        with ready.open("wb") as stream:
            write(stream)
        os.replace(ready, path)


def advance_exclusion(instance, mask, folder, lower, nodes, seconds, planar):
    labels = (str(mask), f"{mask}.tight", f"{mask}.planar")
    if any((folder / f"{label}.json.gz").exists() for label in labels):
        return mask, True, 0, 0
    tight = instance.n >= 6
    label = f"{mask}.planar" if planar else f"{mask}.tight" if tight else str(mask)
    target = folder / f"{label}.json.gz"
    checkpoint = folder / f"{label}.checkpoint.gz"
    support = exclusion_support(instance, mask, lower, planar=planar) if tight else nullcontext()
    with support:
        state = SearchState.load(checkpoint) if checkpoint.exists() else SearchState.start(instance, mask)
        require(state.instance == instance and state.mask == mask, "checkpoint does not match its graph")
        branch_and_bound(state, max_nodes=nodes, seconds_per_node=seconds, time_limit=90)
    if state.frontier:
        state.save(checkpoint)
    else:
        write_archive(target, lambda stream: write_exclusion_tree(state, stream))
    return mask, not state.frontier, len(state.nodes), len(state.frontier)


def localize(instance, mask, points, folder, lower, nodes, seconds, planar):
    path = folder / "localization.json.gz"
    if path.exists():
        with path.open("rb") as source:
            tree = read_localization_tree(source)
    else:
        started = monotonic()
        potential = LJSpec()
        krawczyk = certify_krawczyk(points, potential, instance.U)
        for denominator in (32, 64, 128, 256, 512):
            try:
                krawczyk = certify_krawczyk(points, potential, instance.U, radius=F(1, denominator))
            except ValueError:
                continue
            break
        _, rigidity = certify_rigidity_ball(krawczyk, potential)
        root = candidate_root(instance, mask, lower, planar=planar)
        calls = 0

        def solve(kind, objective):
            nonlocal calls
            model, coefficients, constant = objective
            result = sdp.solve(model, objective=coefficients, constant=constant, seconds=seconds)
            calls += 1
            if calls % 25 == 0:
                print(f"LJ{instance.n} localization solves={calls} "
                      f"wall_seconds={monotonic() - started:.1f}", flush=True)
            return result.certificate

        with candidate_support(root, lower, planar=planar) as model_for_box:
            tree = localize_candidate_graph(root, potential, rigidity, force_rows=sdp,
                                            model_for_box=model_for_box, solve=solve, max_nodes=nodes)
        require(tree["reference_orbits_ordered"] == 1, "candidate has more than one ordered orbit")
        if planar:
            tree["planar_support"] = True
        write_archive(path, lambda stream: write_localization_tree(tree, stream))
    return len(tree["receipts"]), stationary_energy(tree["rigidity"], LJSpec())


def construct_level(n, lower, survey, args):
    potential = LJSpec()
    row = next(row["minimum"] for row in survey if row["n"] == n)
    points = tuple(tuple(map(F, point)) for point in row["coordinates_extended_precision"])
    mask, points = canonical_witness(points, potential)
    energy_upper = certify_witness(points, potential, F(0)).bounds()[1]
    upper = F((energy_upper * 10**11).__floor__() + 2, 10**11)
    folder = RESULTS / f"N{n}"
    output = folder / "exclusion"
    output.mkdir(parents=True, exist_ok=True)
    path = folder / "level.json"
    if path.exists():
        saved = read_json(path)
        require(F(saved["U_N"]) == upper and saved["candidate"] == mask
                and saved["prior_lower_bounds"] == {str(k): str(v) for k, v in lower.items()},
                "existing level does not match the induction")
        separation = unpack_separation(saved["separation"])
    else:
        separation = prove_separation(2, n, potential, upper, lower, TAU)
    require(separation.excludes_short_weak_edges, f"LJ{n} short weak branch remains open")
    instance = InstanceSpec(2, n, "lj", None, upper, TAU, separation.r_min, separation.diameter, True)
    graphs = burnside_census(n, (comb(n, 2) + upper) // (1 - TAU))
    retained, census = census_record(n, upper, lower, graphs)
    require(len(retained) == FILTERED_COUNTS[n] and any(graph.mask == mask for graph in retained),
            f"LJ{n} unexpected graph inventory")
    work = sorted((graph.mask for graph in retained if graph.mask != mask),
                  key=lambda value: (-value.bit_count(), value))
    print(f"LJ{n} U={upper} r_min={separation.r_min} diameter={separation.diameter} "
          f"raw_graphs={len(graphs)} filtered_graphs={len(retained)} candidate={mask}", flush=True)

    planar = n >= args.planar_from
    with ProcessPoolExecutor(max_workers=args.workers) as executor:
        candidate = executor.submit(localize, instance, mask, points, folder, lower,
                                    args.localization_nodes, args.seconds_per_node, planar)
        for round_number in range(1, args.exclusion_rounds + 1):
            if not work:
                break
            remaining = []
            futures = [executor.submit(advance_exclusion, instance, graph, output, lower,
                                       args.exclusion_nodes, args.seconds_per_node, planar) for graph in work]
            for future in as_completed(futures):
                graph, complete, nodes, frontier = future.result()
                if not complete:
                    remaining.append(graph)
                if nodes:
                    print(f"LJ{n} graph={graph} complete={complete} nodes={nodes} "
                          f"frontier={frontier}", flush=True)
            print(f"LJ{n} exclusion round={round_number} remaining={len(remaining)}", flush=True)
            work = remaining
        require(not work, f"LJ{n} unresolved non-candidate graphs: {sorted(work)}")
        leaves, energy = candidate.result()

    proved = rounded_lower(energy[0])
    record = {
        "n": n, "tau": str(TAU), "U_N": str(upper), "L_N_proved": str(proved),
        "prior_lower_bounds": {str(k): str(v) for k, v in lower.items()},
        "candidate": mask, "witness_coordinates": [[str(value) for value in point] for point in points],
        "witness_energy_upper": str(energy_upper), "separation": separation_record(separation),
        "census": census,
    }
    if path.exists():
        require(read_json(path) == record, f"existing LJ{n} certificate differs")
    else:
        write_json(path, record)
    print(f"LJ{n} constructed lower={proved} localization_leaves={leaves}", flush=True)


def verify(through=None):
    command = [sys.executable, "-B", "-S", "-m", VERIFIER]
    if through is None:
        subprocess.run(command, check=True)
    else:
        run = subprocess.run([*command, "--through", str(through)], check=True,
                             stdout=subprocess.PIPE, text=True)
        report = json.loads(run.stdout)
        print(f"LJ{through} prefix replay passed in {report['replay_wall_seconds']:.3f}s",
              flush=True)
        return F(report["L_N_proved"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=FILTERED_COUNTS, default=7)
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--exclusion-rounds", type=int, default=20)
    parser.add_argument("--exclusion-nodes", type=int, default=48)
    parser.add_argument("--seconds-per-node", type=float, default=3)
    parser.add_argument("--localization-nodes", type=int, default=10000)
    parser.add_argument("--planar-from", type=int, choices=(6, 7, 8), default=6,
                        help="first size to use interval planar support for new archives")
    args = parser.parse_args()
    require(min(args.exclusion_rounds, args.exclusion_nodes, args.seconds_per_node,
                args.localization_nodes) > 0, "search budgets must be positive")
    # Four workers and the constructing parent each have a 1.1875 GiB
    # address-space cap. Replay starts after the worker pool has shut down.
    configure_process(1.1875)
    lower = BASE_LOWER.copy()
    survey = read_json(SURVEY)["lj_2d"]
    for n in range(4, args.through + 1):
        construct_level(n, lower, survey, args)
        if n != 7:
            lower[n] = verify(through=n)
    if args.through == 7:
        manifest = {"algorithm": "sha256", "archives": hash_inventory(certificate_inventory(RESULTS))}
        path = RESULTS / MANIFEST
        if path.exists():
            require(read_json(path) == manifest, "existing manifest differs from constructed archives")
        else:
            write_json(path, manifest)
        verify()


if __name__ == "__main__":
    main()
