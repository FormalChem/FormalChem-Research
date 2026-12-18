"""End-to-end 100% stdlib exact-rational verifier for real atomic Li2- (Z=3, N=5 -> N_c(3) <= 4).

ZERO numpy, ZERO scipy, ZERO floating-point arithmetic in any verification step!
Verifies:
  1. Exact rational exterior gaps (j=1, 2) against U = -374851/50000 (-7.49702).
  2. Exact rational zero-Barta analytical tail bound for max(r_i) >= 700.
  3. All 4 exact-rational 1D radial Riccati Bernstein certificates (li5_p2_radial.json).
  4. Exact binary-tree partition of the ordered simplex 0 <= r1 <= ... <= r5 <= 700 (disjoint interiors).
  5. Every single one of the 107,964 leaves (outer, triangle, p1_gram, p12+Barta+Bernstein).
  6. Exact rational positive global margin: occupation + TARGET - BETA * U = 191/20000 > 0.
"""
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).parent))
import li5_p2_radial as rad
import li5_geometry_p2 as lg


def verify_chunk(chunk):
    """Verify a chunk of (box, path, kind, payload) in 100% exact rational arithmetic."""
    lowest = None
    counts = {"outer": 0, "triangle": 0, "p1_gram": 0, "p12": 0}
    rank_uv = {}
    for box, path, kind, payload in chunk:
        if kind == "outer":
            bound = lg.bound_zero_barta_q(box, outer=True)
        elif kind == "triangle":
            bound = lg.bound_zero_barta_q(box, outer=False)
        elif kind == "p1_gram":
            sub, fac = payload
            if not (sub == sorted(set(sub)) and set(sub) <= set(range(lg.N)) and len(sub) >= 2):
                raise ValueError("invalid Gram subset")
            if not (fac and all(len(v) == lg.N for v in fac)):
                raise ValueError("invalid Gram factors")
            K = lg.gram_matrix_q(fac)
            if not all(K[i][j] > 0 for i, j in combinations(sub, 2)):
                raise ValueError("nonpositive Gram pair coefficient")
            bound = lg.bound_zero_barta_q(box, K, sub)
        elif kind == "p12":
            cert = lg.decode_cert(payload)
            key = f"{len(cert['U'])},{len(cert['V'])}"
            rank_uv[key] = rank_uv.get(key, 0) + 1
            bound = lg.verify_p12_constc_q(box, cert)
        else:
            raise ValueError(kind)
        if bound < lg.TARGET:
            raise ValueError(f"leaf {path} ({kind}) below target: {bound}")
        lowest = bound if lowest is None else min(lowest, bound)
        counts[kind] += 1
    return len(chunk), str(lowest), counts, rank_uv


def main():
    t0 = time.monotonic()
    base = Path(__file__).parent

    # 1. Verify exterior gaps + tail bound
    gaps = rad.verify_gaps()
    tb = rad.tail_bound(rad.MAX_R)
    if tb < rad.GEOMETRY_TARGET:
        raise ValueError("tail bound below target")
    print(f"[1/4] Exterior gaps (j=1,2) & zero-Barta tail (R_max={rad.MAX_R}, bound={float(tb):.4f} >= {float(rad.GEOMETRY_TARGET)}) VERIFIED.", flush=True)

    # 2. Verify all 4 1D radial Riccati Bernstein certificates
    t_rad = time.monotonic()
    rad_infos = json.loads((base / "li5_p2_radial.json").read_text())
    if len(rad_infos) != len(rad.THRESHOLDS):
        raise ValueError("radial certificate count differs")
    radial_rep = [rad.replay_level(info, ell, ncut, tau, rad.PROBLEM)
                  for info, (ell, ncut, tau, _) in zip(rad_infos, rad.THRESHOLDS)]
    occupation = 2 * rad.THRESHOLDS[0][2] + 2 * rad.THRESHOLDS[1][2] + min(rad.THRESHOLDS[2][2], rad.THRESHOLDS[3][2])
    exact_margin = occupation + lg.TARGET - rad.BETA * rad.U
    if exact_margin <= 0:
        raise ValueError("nonpositive global margin")
    rad_sec = time.monotonic() - t_rad
    print(f"[2/4] 4 radial Riccati certificates VERIFIED in {rad_sec:.2f}s (occupation={occupation}, exact_margin={exact_margin} = {float(exact_margin):+.6f}).", flush=True)

    # 3. Verify exact tree partition of the ordered radial simplex
    t_tree = time.monotonic()
    info = json.loads((base / "li5_geometry_final.json").read_text())
    if info["status"] != "certified":
        raise ValueError("geometry status must be certified")
    if Q(info["target"]) != lg.TARGET or Q(info["max_r"]) != lg.MAX_R:
        raise ValueError("geometry target or maximum radius differs")
    splits = info["splits"]
    records = {row[0]: row[1:] for row in info["records"]}
    if not (len(records) == len(info["records"]) == info["leaves"]):
        raise ValueError("duplicate leaf or inconsistent leaf count")

    active = [(((Q(0), lg.MAX_R),) * lg.N, "")]
    leaf_items = []
    seen = set()
    max_depth = 0
    while active:
        box, path = active.pop()
        if path in records:
            if path in splits:
                raise ValueError(f"Path {path} in both records and splits!")
            kind, payload = records[path]
            leaf_items.append((box, path, kind, payload))
            seen.add(path)
            if len(path) > max_depth:
                max_depth = len(path)
            continue
        if path not in splits:
            raise ValueError(f"GAP IN TREE at path={path}!")
        axis, cut_str = splits[path]
        if not (0 <= axis < lg.N):
            raise ValueError("invalid split axis")
        cut = None if cut_str is None else Q(cut_str)
        for j, ch in enumerate(lg.split_box(box, axis, cut)):
            active.append((ch, path + str(j)))
    if seen != set(records):
        raise ValueError("unreachable leaf records")
    tree_sec = time.monotonic() - t_tree
    print(f"[3/4] Exact binary-tree partition of the ordered simplex 0 <= r1 <= ... <= r5 <= {lg.MAX_R} "
          f"VERIFIED ({len(leaf_items)} leaves, max_depth={max_depth}, closed sub-boxes cover the simplex "
          f"with pairwise disjoint interiors and meet only on slicing faces) in {tree_sec:.2f}s.", flush=True)

    # 4. Verify all 107,964 leaves in 100% exact rational arithmetic across 6 stdlib workers
    t_leaves = time.monotonic()
    chunk_size = 2000
    chunks = [leaf_items[i:i + chunk_size] for i in range(0, len(leaf_items), chunk_size)]
    lowest = None
    verified_total = 0
    tier_counts = {"outer": 0, "triangle": 0, "p1_gram": 0, "p12": 0}
    rank_uv_tot = {}

    with ProcessPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(verify_chunk, ch) for ch in chunks]
        for fut in as_completed(futs):
            cnt, low_str, tc, ruv = fut.result()
            verified_total += cnt
            lv = Q(low_str)
            lowest = lv if lowest is None else min(lowest, lv)
            for k, v in tc.items():
                tier_counts[k] += v
            for k, v in ruv.items():
                rank_uv_tot[k] = rank_uv_tot.get(k, 0) + v
            if verified_total % 10000 < chunk_size or verified_total == len(leaf_items):
                print(f"  replayed {verified_total}/{len(leaf_items)} leaves ({time.monotonic()-t_leaves:.1f}s, lowest={float(lowest):.6f})", flush=True)

    if not (verified_total == len(leaf_items) == info["leaves"]):
        raise ValueError("verified leaf count differs")
    if lowest < lg.TARGET:
        raise ValueError("minimum leaf bound below target")
    leaves_sec = time.monotonic() - t_leaves
    total_sec = time.monotonic() - t0

    summary = dict(
        status="FULLY_CERTIFIED_AND_REPLAYED_EXACT_RATIONAL",
        theorem="Real atomic Li2- (Z=3, N=5) has no bound state below U = -374851/50000 (-7.49702 Ha) => N_c(3) <= 4",
        stdlib_only_replay=True,
        parameters=dict(
            Z=rad.Z, N=rad.N,
            beta=str(rad.BETA), theta=str(rad.THETA), U=str(rad.U),
            b=[str(x) for x in rad.B], d=[str(x) for x in rad.D], rate=[str(x) for x in rad.RATE],
            p_effective_ell=str(rad.P_EFFECTIVE_ELL),
            knots=[str(x) for x in rad.KN],
            screen=[str(x) for x in rad.FIELD],
            max_r=str(rad.MAX_R),
            outer_c=str(rad.OUTER_C),
        ),
        exact_bounds=dict(
            occupation=str(occupation),
            occupation_float=float(occupation),
            geometry_target=str(lg.TARGET),
            geometry_target_float=float(lg.TARGET),
            geometry_lowest_leaf=str(lowest),
            geometry_smallest_slack=float(lowest - lg.TARGET),
            tail_bound=str(tb),
            tail_bound_float=float(tb),
            minus_beta_U=str(-rad.BETA * rad.U),
            exact_margin=str(exact_margin),
            exact_margin_float=float(exact_margin),
        ),
        gaps=gaps,
        radial=radial_rep,
        geometry=dict(
            leaves=verified_total,
            max_depth=max_depth,
            tier_counts=tier_counts,
            p12_rank_uv_histogram=rank_uv_tot,
            file_bytes=(base / "li5_geometry_final.json").stat().st_size,
        ),
        timing=dict(
            radial_replay_seconds=rad_sec,
            tree_walk_seconds=tree_sec,
            leaves_replay_6core_seconds=leaves_sec,
            total_replay_seconds=total_sec,
        ),
    )
    out = base / "li5_p2_breakthrough_summary.json"
    out.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"\n[4/4] ALL {verified_total} LEAVES + 4 RADIAL LEVELS + GAPS + TAIL VERIFIED IN {total_sec:.2f}s!", flush=True)
    print(json.dumps(summary["exact_bounds"], indent=2))
    print(json.dumps(summary["geometry"], indent=2))


if __name__ == "__main__":
    main()
