"""Find and close the exact remaining 19 unvisited boxes in li5_geometry_final.json across 6 cores!"""
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as Q
import json
import os
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).parent))
import li5_geometry_p2 as lg


def main():
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"
    t0 = time.monotonic()

    path_json = Path(__file__).parent / "li5_geometry_final.json"
    info = json.loads(path_json.read_text())
    splits = info["splits"]
    records = {row[0]: row[1:] for row in info["records"]}

    # Walk tree from root [0, 700]^5 to locate the EXACT unvisited frontier boxes!
    active = [(((Q(0), lg.MAX_R),) * lg.N, "")]
    unvisited_boxes = []
    visited_leaves = 0
    while active:
        box, path = active.pop()
        if path in records:
            visited_leaves += 1
            continue
        if path in splits:
            axis, cut_str = splits[path]
            cut = None if cut_str is None else Q(cut_str)
            for j, ch in enumerate(lg.split_box(box, axis, cut)):
                active.append((ch, path + str(j)))
        else:
            unvisited_boxes.append((box, path))

    print(f"Tree walk: {visited_leaves} certified leaves, {len(unvisited_boxes)} unvisited boxes to close!", flush=True)
    for box, p in unvisited_boxes:
        print(f"  unvisited d={len(p):2d} lo={[round(float(a),3) for a,_ in box]} hi={[round(float(b),3) for _,b in box]}", flush=True)

    tasks = [(box, path, 60000) for box, path in unvisited_boxes]
    all_records = list(info["records"])
    all_splits = dict(splits)
    all_done = True
    fails = []
    rem_unvisited = 0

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
                rem_unvisited += res["unvisited"]
                if res["fail"] is not None:
                    fails.append(res["fail"])
            print(f"[{done_cnt:2d}/{len(tasks)}] d={len(res['prefix']):2d} done={res['done']} leaves={res['leaves']:5d} {res['tier_counts']} t={res['seconds']:.1f}s (total={len(all_records)})", flush=True)

    tier_counts = {"outer": 0, "triangle": 0, "p1_gram": 0, "p12": 0}
    for _, kind, _ in all_records:
        tier_counts[kind] += 1

    final = dict(
        status="certified" if all_done else "partial",
        target=str(lg.TARGET),
        max_r=str(lg.MAX_R),
        tail_bound=str(lg.rad.tail_bound(lg.MAX_R)),
        leaves=len(all_records),
        tier_counts=tier_counts,
        max_depth=max((len(x[0]) for x in all_records), default=0),
        unvisited=rem_unvisited,
        fails=fails[:5],
        close_seconds=time.monotonic() - t0,
        splits=all_splits,
        records=all_records,
    )
    path_json.write_text(json.dumps(final, separators=(",", ":")) + "\n")
    print("FINAL SUMMARY:", {k: v for k, v in final.items() if k not in ("records", "splits")}, flush=True)


if __name__ == "__main__":
    main()
