"""Run the five landscape certifications and the exact row and separation gates."""

import json
from dataclasses import replace
from fractions import Fraction as F
from io import BytesIO
import os
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
from time import monotonic

# Install the blocker before importing either proof implementation.
from .master_verify import THREAD_VARIABLES, check_row_family_soundness, check_separation_identities
from .localization import (
    _exact_q, _ordered_actions, _replay_krawczyk, certify_krawczyk, certify_rigidity_ball,
    certify_witness, localize_candidate_graph, read_localization_tree, strong_anchor_orders,
    verify_localization_tree, verify_rigidity_ball, write_localization_tree,
)
from .interval160 import Interval
from .potentials import LJSpec, MorseSpec
from .schema import BoxModelSpec, InstanceSpec, assert_no_clarabel


CASES = (
    ("LJ4", "lj_2d", 4, None, "C2v"),
    ("LJ7", "lj_2d", 7, None, "C6v"),
    ("M5(6)", "morse_3d", 5, 6, "D3h"),
    ("M8(3)", "morse_3d", 8, 3, "D2d"),
    ("M8(6)", "morse_3d", 8, 6, "Cs"),
)


def _check(condition, message):
    if not condition:
        raise RuntimeError(message)


def _certificate(data, n, rho, potential, point_group):
    record = next(x["minimum"] for x in data if x["n"] == n and x.get("rho") == rho)
    _check(record["point_group"] == point_group, "landscape point group differs")
    points = record["coordinates_extended_precision"]
    upper = F(record["energy_extended_precision"]) + F(1, 10**9)
    witness = certify_witness(points, potential, upper)
    krawczyk = certify_krawczyk(points, potential, upper)
    certificate, payload = certify_rigidity_ball(krawczyk, potential)
    payload = json.loads(json.dumps(payload))
    _check(certificate == verify_rigidity_ball(payload, potential), "rigidity replay disagrees")
    _check(all(F(payload[key]) > 0 for key in
               ("lambda_0", "R_max", "epsilon_max", "D_max", "gershgorin_margin")),
           "rigidity parameters must be positive")
    d, tau = len(points[0]), F(1, 4)
    q = _exact_q(certificate.center)
    mask = sum(1 << e for e, s in enumerate(q)
               if potential.energy_interval(Interval.rational(s)).bounds()[0] > -tau)
    instance = InstanceSpec(d, n, "lj" if rho is None else "morse",
                            None if rho is None else F(rho), upper, tau, F(4, 5), F(3), True)
    root = BoxModelSpec(instance, mask, tuple((instance.r_min**2, instance.diameter**2) for _ in q),
                        {}, order=strong_anchor_orders(n, mask))
    reps = _ordered_actions(root, potential, _replay_krawczyk(krawczyk, potential))
    result = {key: payload[key] for key in ("R_max", "epsilon_max", "D_max", "lambda_0",
                                          "gershgorin_margin", "minimum_squared_distance",
                                          "reference_error_squared")}
    result.update(point_group=point_group, witness_energy_upper=str(witness.bounds()[1]),
                  contraction_inf=krawczyk["contraction_inf"], reference_orbits_ordered=len(reps),
                  violations=0)

    if n == 7 or (n == 8 and rho == 3):
        # Exercise the real candidate-tree constructor and archive replay on
        # narrow boxes about each exact representative.
        trees = []
        for action in reps:
            narrow = replace(root, box=tuple((q[e]-F(1, 10000), q[e]+F(1, 10000)) for e in action))
            tree = localize_candidate_graph(narrow, potential, payload, max_nodes=1)
            stream = BytesIO()
            write_localization_tree(tree, stream)
            stream.seek(0)
            summary = verify_localization_tree(narrow, potential, read_localization_tree(stream))
            _check(summary.localized_leaves == 1 and summary.excluded_leaves == 0
                   and summary.reference_orbits_ordered == len(reps), "candidate tree replay differs")
            trees.append(tree["receipts"]["0"]["closure"])
        result["localization_tree_leaves"] = trees
    return result


def main():
    started = monotonic()
    _check(all(os.environ.get(name) == "1" for name in THREAD_VARIABLES), "set each worker limit to 1")
    try:
        import clarabel
    except ImportError as exc:
        _check("exact replay does not permit Clarabel" in str(exc), "NoClarabel did not intercept import")
    else:
        raise RuntimeError("NoClarabel did not block Clarabel")
    assert_no_clarabel()

    coordinates = Path(__file__).resolve().parent.parent / "recon" / "landscape_survey.json"
    data = json.loads(coordinates.read_text(encoding="utf-8"))
    for name, family, n, rho, symmetry in CASES:
        potential = LJSpec() if rho is None else MorseSpec(rho)
        result = _certificate(data[family], n, rho, potential, symmetry)
        print(json.dumps({"configuration": name, **result}, sort_keys=True), flush=True)

    for potential, d in ((LJSpec(), 2), (MorseSpec(3), 3), (MorseSpec(6), 3)):
        rows = check_row_family_soundness(potential, d)
        separation = check_separation_identities(potential, d)
        label = "LJ" if isinstance(potential, LJSpec) else f"Morse({potential.rho})"
        print(json.dumps({"potential": label, "d": d, "rows": rows, "separation": separation},
                         sort_keys=True), flush=True)
        _check(rows["violations"] == separation["violations"] == 0, f"{label} pressure gate failed")

    assert_no_clarabel()
    elapsed = monotonic() - started
    print(json.dumps({"clarabel_imported": False, "verified_configurations": len(CASES),
                      "total_failures": 0, "wall_time": elapsed,
                      "peak_rss_kib": getrusage(RUSAGE_SELF).ru_maxrss}, sort_keys=True))
    _check(elapsed < 60, "WP-1B smoke exceeded 60 seconds")


if __name__ == "__main__":
    main()
