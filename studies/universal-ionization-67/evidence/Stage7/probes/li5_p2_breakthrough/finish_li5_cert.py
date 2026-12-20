"""Finish the final 2 core subtrees of li5_geometry_certified.json across 6 cores and merge into li5_geometry_final.json."""
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as Q
import json
import os
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).parent))
import li5_geometry_p2 as lg


def box_for_prefix(splits, prefix):
    box = ((Q(0), lg.MAX_R),) * lg.N
    for i, ch in enumerate(prefix):
        ax, cut_str = splits[prefix[:i]]
        box = lg.split_box(box, ax, None if cut_str is None else Q(cut_str))[int(ch)]
    return box


def main():
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"
    import numpy as np
    from scipy.optimize import minimize

    t0 = time.monotonic()
    src = Path(__file__).parent / "li5_geometry_certified.json"
    dst = Path(__file__).parent / "li5_geometry_final.json"
    info = json.loads(src.read_text())

    # The 2 unfinished prefixes from task-220
    todo_prefixes = [
        "00000000000000000000000000001",
        "00000000000000000000000000000",
    ]

    # Keep all already-certified records and splits OUTSIDE todo_prefixes
    kept_records = [r for r in info["records"] if not any(r[0].startswith(p) for p in todo_prefixes)]
    kept_splits = {k: v for k, v in info["splits"].items() if not any(k.startswith(p) for p in todo_prefixes)}
    print(f"Kept {len(kept_records)} already-certified leaves and {len(kept_splits)} splits from 158/160 subtrees.", flush=True)

    # Smart BFS expand the 2 unfinished prefixes into 64 balanced tasks!
    queue = [(box_for_prefix(info["splits"], p), p) for p in todo_prefixes]
    bfs_accepted = []
    bfs_splits = {}
    while queue and len(queue) < 96:
        box, path = queue.pop(0)
        low = lg.bound_zero_barta_q(box, outer=True)
        if low >= lg.TARGET:
            bfs_accepted.append([path, "outer", None])
            continue
        low2 = lg.bound_zero_barta_q(box, outer=False)
        if low2 >= lg.TARGET:
            bfs_accepted.append([path, "triangle", None])
            continue
        rel_w_big = max(float(b - a) / (1.0 + float(a)) for a, b in box)
        cert_g = False
        if rel_w_big < 1.1:
            mid = [(a + b) / 2 for a, b in box]
            opts = [tuple(i for i, r in enumerate(mid) if 3 * r >= mid[-1]),
                    tuple(range(lg.N)), (1, 2, 3, 4), (2, 3, 4)]
            for sub in list(dict.fromkeys(s for s in opts if len(s) >= 2)):
                fac = lg.propose_p1_gram(box, sub, np, minimize)
                bg = lg.bound_zero_barta_q(box, lg.gram_matrix_q(fac), sub)
                if bg >= lg.TARGET:
                    bfs_accepted.append([path, "p1_gram", [list(sub), fac]])
                    cert_g = True
                    break
        if cert_g:
            continue
        cut = None
        axis = None
        for m in (0, 1):
            if box[m][0] < lg.B_MOM[m] < box[m][1] and float(box[m][1] - box[m][0]) < 1.5:
                axis = m
                cut = lg.B_MOM[m]
                break
        if axis is None:
            axis = max(range(lg.N), key=lambda i: float(box[i][1] - box[i][0]) / (0.4 + float(box[i][0])))
        bfs_splits[path] = [axis, None if cut is None else str(cut)]
        for j, ch in enumerate(lg.split_box(box, axis, cut)):
            queue.append((ch, path + str(j)))

    print(f"Expanded final 2 prefixes into {len(queue)} balanced core tasks (+{len(bfs_accepted)} BFS pruned) in {time.monotonic()-t0:.2f}s", flush=True)

    tasks = [(box, path, 25000) for box, path in queue]
    all_records = kept_records + bfs_accepted
    all_splits = dict(kept_splits)
    all_splits.update(bfs_splits)

    all_done = True
    fails = []
    unvisited = 0
    with ProcessPoolExecutor(max_workers=6) as ex:
        futs = {ex.submit(lg.solve_subtree, t): t for t in tasks}
        done_cnt = 0
        for fut in as_completed(futs):
            res = fut.result()
            done_cnt += 1
            all_records.extend(res["records"])
            all_splits.update(res["splits"])
            if not res["done"]:
                all_done = False
                unvisited += res["unvisited"]
                if res["fail"] is not None:
                    fails.append(res["fail"])
            print(f"[{done_cnt:2d}/{len(tasks)}] prefix={res['prefix'][-10:]} done={res['done']} leaves={res['leaves']:4d} {res['tier_counts']} t={res['seconds']:.1f}s (total={len(all_records)})", flush=True)

    tier_counts = {"outer": 0, "triangle": 0, "p1_gram": 0, "p12": 0}
    for _, kind, _ in all_records:
        tier_counts[kind] += 1

    merged = dict(
        status="certified" if all_done else "partial",
        target=str(lg.TARGET),
        max_r=str(lg.MAX_R),
        tail_bound=str(lg.rad.tail_bound(lg.MAX_R)),
        leaves=len(all_records),
        tier_counts=tier_counts,
        max_depth=max((len(x[0]) for x in all_records), default=0),
        unvisited=unvisited,
        fails=fails[:5],
        finish_seconds=time.monotonic() - t0,
        splits=all_splits,
        records=all_records,
    )
    dst.write_text(json.dumps(merged, separators=(",", ":")) + "\n")
    print("MERGED SUMMARY:", {k: v for k, v in merged.items() if k not in ("records", "splits")}, flush=True)


if __name__ == "__main__":
    main()
