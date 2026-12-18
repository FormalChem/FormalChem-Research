"""Calibrate proxies for unbenchmarked tiers. Never write or compile Lean."""

import json
import os
import random
import time

from forest import BENCH, HERE, TIERS, geo, integer_bernstein, sample, verify_chunk
from bench_fast_li5 import emit_leaf, qlit

# bench_fast_li5 sets single-threaded BLAS on import. No BLAS here.
os.environ["OMP_NUM_THREADS"] = os.environ["OPENBLAS_NUM_THREADS"] = "2"


def main():
    t = time.monotonic()
    roots, nodes, leaves, _ = sample()
    geo.bernstein_nonneg = integer_bernstein
    by_tier = {k:[] for k in TIERS}
    for p,(k,w) in leaves.items():
        by_tier[k].append((nodes[p],p,k,w))
    by_tier["p12"] = random.Random(BENCH["seed"]).sample(by_tier["p12"],256)
    timing, size, n = {}, {}, {}
    for k,items in by_tier.items():
        n[k] = len(items)
        start = time.process_time()
        verify_chunk(items)
        timing[k] = (time.process_time()-start)/n[k]
        if k != "p12":
            size[k] = sum(len(emit_leaf(p,b,k,w,"leaf").encode()) for b,p,k,w in items)/n[k]
    packed = BENCH["measurements"]["packed50"]
    size["p12"] = packed["source_bytes"]/packed["batch_leaves"]
    # Recover the cut from the lower child on the original split axis.
    from forest import BASE
    splits = json.loads((BASE/BENCH["source"]).read_bytes())["splits"]
    rows = [(box,splits[p][0],nodes[p+"0"][splits[p][0]][1])
            for p,box in nodes.items() if p not in leaves]
    start = time.process_time()
    for box,axis,cut in rows:
        geo.split_box(box,axis,cut)
    n["assembly"] = len(rows)
    timing["assembly"] = (time.process_time()-start)/len(rows)
    size["assembly"] = sum(len(f"(.split {i} {qlit(cut)}  )".encode()) for _,i,cut in rows)/len(rows)
    data = dict(units=n,python_cpu_s_per_unit=timing,source_bytes_per_unit=size,
                seconds=round(time.monotonic()-t,3),cpu_s=round(time.process_time(),3))
    (HERE/"calibration.json").write_text(json.dumps(data,indent=2)+"\n")
    print(data)


if __name__ == "__main__":
    main()
