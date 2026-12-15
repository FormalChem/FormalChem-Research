"""Run the WP-1A proof paths and replay their certificates in a fresh process."""

from dataclasses import asdict
from fractions import Fraction as F
from itertools import combinations
from io import BytesIO
import json
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

from .branch_and_bound import SearchState, _instance_json, _read_instance, exclude_graphs, verify_exclusion_tree
from .census import burnside_census, canonical, verify_census
from .interval160 import Interval
from .potentials import LJSpec, MorseSpec
from .schema import InstanceSpec, NoClarabel, SeparationResult, assert_no_clarabel
from .separation import prove_separation, replay_separation

MODULE = "Conjectures.MorseAnd2DLJ.m8_engine.core._smoke_wp1a"
THREAD_ENV = {name: "1" for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
                                    "MKL_NUM_THREADS", "RAYON_NUM_THREADS")}


def _separation_json(result):
    return {key: str(value) if isinstance(value, F) else value
            for key, value in asdict(result).items()}


def _read_separation(row):
    return SeparationResult(F(row["r_min"]), F(row["diameter"]), row["tier"],
                            F(row["short_root_upper"]), F(row["weak_root_lower"]),
                            F(row["weak_root_upper"]), tuple(row["certificates"]))


def _replay():
    sys.meta_path.insert(0, NoClarabel())
    records = json.load(sys.stdin)
    counts = []
    for row in records:
        instance = _read_instance(row["instance"])
        separation = _read_separation(row["separation"])
        lower = {int(k): F(value) for k, value in row["subclusters"].items()}
        potential = LJSpec() if instance.potential_kind == "lj" else MorseSpec(instance.rho)
        replay_separation(instance.d, instance.n, potential, instance.U, lower, instance.tau, separation)
        details = {"label": row["label"], "r_min": str(separation.r_min),
                   "diameter": str(separation.diameter), "tier": separation.tier,
                   "short_root_upper": round(float(separation.short_root_upper), 12),
                   "strict_short": separation.excludes_short_weak_edges}
        if "archive" in row:
            archive = BytesIO(bytes.fromhex(row["archive"]))
            details["census_mass"] = verify_census(instance.n, 1, row["census"])
            stats = verify_exclusion_tree(archive, instance, 0, digest=row["digest"])
            if stats["psd_leaves"] < 1:
                raise RuntimeError("SDP archive lacks a nonzero integer PSD factor")
            details.update(stats)
        counts.append(details)
    assert_no_clarabel()
    print(json.dumps({"clarabel_imported": False, "failures": 0, "results": counts}, sort_keys=True))


def main():
    os.environ.update(THREAD_ENV)
    started = monotonic()
    survey = Path(__file__).resolve().parent.parent / "recon" / "landscape_survey.json"
    data = json.loads(survey.read_text(encoding="utf-8"))
    # Survey values are conditional lower-bound inputs for larger clusters.
    # Round down for those inputs and round up for the witness energy target.
    grids = {
        ("lj", None): data["lj_2d"],
        ("morse", 3): [row for row in data["morse_3d"] if row["rho"] == 3],
        ("morse", 6): [row for row in data["morse_3d"] if row["rho"] == 6],
    }

    def energy(kind, rho, size, upper):
        row = next(row for row in grids[kind, rho] if row["n"] == size)
        e = F(row["minimum"]["energy_extended_precision"]) * 10**9
        return F(e.__ceil__() if upper else e.__floor__(), 10**9)

    records = []
    cases = [
        ("2D LJ4", 2, 4, "lj", None, F(1, 10), {2: F(-1), 3: F(-3)}, True),
        ("3D Morse M5(6)", 3, 5, "morse", 6, F(1, 5), {3: F(-3), 4: F(-6)}, True),
        ("2D LJ7", 2, 7, "lj", None, F(1, 10), {k: energy("lj", None, k, False) for k in (4, 5, 6)}, False),
        ("3D Morse M8(6)", 3, 8, "morse", 6, F(1, 10),
         {4: F(-6), **{k: energy("morse", 6, k, False) for k in (5, 6, 7)}}, False),
        ("3D Morse M8(3)", 3, 8, "morse", 3, F(3, 10),
         {4: F(-6), **{k: energy("morse", 3, k, False) for k in (5, 6, 7)}}, False),
    ]
    for label, d, n, kind, rho, tau, lower, exclude in cases:
        potential = LJSpec() if kind == "lj" else MorseSpec(rho)
        U = energy(kind, rho, n, True)
        surveyed = next(row["minimum"] for row in grids[kind,rho] if row["n"] == n)
        points = tuple(tuple(F(a) for a in row) for row in surveyed["coordinates_extended_precision"])
        q = tuple(sum((a-b)**2 for a,b in zip(x,y,strict=True)) for x,y in combinations(points,2))
        energies = tuple(potential.energy_interval(Interval.rational(x)) for x in q)
        if sum(value.bounds()[1] for value in energies) > U:
            raise RuntimeError("directed witness energy exceeds smoke threshold")
        separation = prove_separation(d, n, potential, U, lower, tau, force_case_seconds=20)
        print(label, f"r_min={separation.r_min}", f"D={separation.diameter}",
              f"tier={separation.tier}", f"strict_short={separation.excludes_short_weak_edges}", flush=True)
        instance = InstanceSpec(d, n, kind, None if rho is None else F(rho), U, tau,
                                separation.r_min, separation.diameter, True)
        row = {"label": label, "instance": _instance_json(instance),
               "separation": _separation_json(separation),
               "subclusters": {k: str(value) for k, value in lower.items()}}
        if exclude:
            graphs = burnside_census(n, 1)
            if len(graphs) != 2:
                raise RuntimeError("smoke census expected two graph orbits")
            if any(value.bounds()[0] <= -tau <= value.bounds()[1] for value in energies):
                raise RuntimeError("witness weak-edge threshold is unresolved")
            labelled = sum(1 << e for e,value in enumerate(energies) if value.bounds()[0] > -tau)
            candidate = canonical(n,labelled)[0]
            if candidate != 1:
                raise RuntimeError("witness must have the single-weak-edge graph")
            states = {}
            partial, _ = exclude_graphs(instance, graphs, lower, candidates=(candidate,), states=states,
                                        max_nodes=1, time_limit=8)
            if isinstance(partial[0], SearchState):
                states[0] = SearchState.restore(json.loads(json.dumps(states[0].checkpoint())))
            proofs, manifest = exclude_graphs(instance, graphs, lower, candidates=(candidate,), states=states,
                                             max_nodes=100, time_limit=10)
            if not isinstance(proofs.get(0), bytes):
                raise RuntimeError("all-strong graph did not produce a complete SDP tree")
            row.update(archive=proofs[0].hex(), digest=manifest["0.json.gz"], census=graphs)
        records.append(row)
    child = subprocess.run([sys.executable, "-B", "-m", MODULE, "--replay"], input=json.dumps(records),
                           text=True, capture_output=True, check=True, timeout=20,
                           env=os.environ | THREAD_ENV)
    print(child.stdout.rstrip(), flush=True)
    elapsed = monotonic() - started
    print(f"wall_seconds={elapsed:.3f}", flush=True)
    unresolved = [row["label"] for row in records
                  if not _read_separation(row["separation"]).excludes_short_weak_edges]
    if unresolved:
        raise RuntimeError("Short-root proof unresolved for " + ", ".join(unresolved))
    if elapsed >= 60:
        raise RuntimeError("WP-1A smoke takes more than 60 seconds")


if __name__ == "__main__":
    if sys.argv[1:] == ["--replay"]:
        _replay()
    else:
        main()
