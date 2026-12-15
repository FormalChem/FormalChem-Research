"""Replay the selected replacements and project costs from the measured forest."""
from collections import Counter
from fractions import Fraction as Q
import gzip
import json
import math
import platform
import time

from forest import BENCH, HERE, TARGET, TIERS, geo, sample
from support import certify


def read(name):
    return json.loads((HERE / name).read_bytes())


def replay_merges(counts):
    roots,nodes,leaves,_ = sample()
    merged = json.loads(gzip.decompress((HERE/"merges.json.gz").read_bytes()))
    sizes = Counter()
    actual = Counter()
    def visit(p):
        if p in merged:
            tier,expected,data = merged.pop(p)
            if tier == "p12":
                seed,(K,s),planes = data
                original = geo.decode_cert(leaves[seed][1]) if seed else {"U":[],"V":[]}
                dual = (list(map(Q,K)),list(map(Q,s)),original["U"],original["V"])
                support = [tuple(map(Q,row)) for row in planes]
                bound = certify(nodes[p],dual,support)
            elif tier == "p1_gram":
                sub,fac = leaves[data][1]
                bound = geo.bound_zero_barta_q(nodes[p],geo.gram_matrix_q(fac),sub)
            elif tier in ("triangle","outer"):
                bound = geo.bound_zero_barta_q(nodes[p],outer=tier=="outer")
            else:
                raise ValueError(tier)
            if bound != Q(expected) or bound < TARGET or p in leaves:
                raise ValueError(p)
            actual[tier] += 1
            return
        if p in leaves:
            actual[leaves[p][0]] += 1
            return
        visit(p+"0")
        visit(p+"1")
    # Count source leaves per replacement, including nested splits.
    def size(p):
        n = 1 if p in leaves else size(p+"0")+size(p+"1")
        if p in merged:
            sizes[n] += 1
        return n
    for p in roots:
        size(p)
        visit(p)
    if merged or actual != Counter(counts["post_merge_by_tier"]):
        raise ValueError("inconsistent selected forest")
    return dict(selected_subtrees=sum(sizes.values()),source_leaves_covered=sum(k*v for k,v in sizes.items()),
                more_than_two_leaves=sum(v for k,v in sizes.items() if k>2),max_leaves=max(sizes),
                exact_replay="pass")


def project(counts,calibration):
    packed = BENCH["measurements"]["packed50"]
    times = calibration["python_cpu_s_per_unit"]
    sizes = calibration["source_bytes_per_unit"]
    full = BENCH["tiers"]
    original,after = counts["original_by_tier"],counts["post_merge_by_tier"]
    leaves = {k:math.ceil(Q(full[k]*after[k],original[k])) for k in TIERS}
    units = dict(leaves,assembly=sum(leaves.values())-1)
    table = {}
    for k,n in units.items():
        ratio = times[k]/times["p12"]
        wall = packed["wall_s_per_leaf"]*ratio
        cpu = packed["cpu_s_per_leaf"]*ratio
        size = packed["olean_bytes"]/packed["batch_leaves"]*(sizes[k]/sizes["p12"])
        table[k] = dict(units=n,wall_s_per_unit=wall,cpu_s_per_unit=cpu,olean_bytes_per_unit=size,
                        wall_min_8_slots=wall*n/480,cpu_min=cpu*n/60,olean_GiB=size*n/2**30)
    totals = {k:sum(row[k] for row in table.values()) for k in ("wall_min_8_slots","cpu_min","olean_GiB")}
    totals["ideal_cpu_min_8_slots"] = totals["cpu_min"]/8
    return dict(source_leaves=sum(full.values()),source_by_tier=full,projected_leaves=sum(leaves.values()),
                method="ceil(full[k] * slice_after[k] / slice_before[k]) per output tier, including replacements. One assembly unit per remaining binary split.",
                slots=8, calibration="bench_compact_results.json measurements.packed50, 50 original p12 leaves",
                assumptions=[
                    "All p12 charged at packed50 rates, including new tensor certificates. New checker not benchmarked.",
                    "Other tiers and assembly are proxies. Time scales by exact Python replay CPU ratios, size by generated source byte ratios. No Lean measurements for those units.",
                    "Split proxy covers child construction and split syntax. Ideal slot utilization. Imports, queue and audits excluded."
                ],per_tier=table,totals=totals,full_tree_lean="not_run")


def main():
    start = time.monotonic()
    counts = read("counts.json")
    replay = read("replay.json")
    calibration = read("calibration.json")
    base = next(r for r in BENCH["forest"]["results"]
                if r["target"]==str(TARGET) and r["method"]=="unrestricted")
    if (counts["original_leaves"]!=base["slice_original"] or counts["roots"]!=BENCH["forest"]["roots"]
            or counts["internal_nodes"]!=BENCH["forest"]["active_splits"]
            or counts["original_by_tier"]!=replay["verified_by_tier"]
            or counts["original_by_tier"]["p12"]!=base["original_p12"] or Q(replay["minimum_bound"])<TARGET):
        raise ValueError("forest differs from benchmark")
    checked = replay_merges(counts)
    projection = project(counts,calibration)
    total = projection["totals"]
    gate = dict(wall_min_8_slots_lt_60=total["wall_min_8_slots"]<60,
                olean_GiB_lt_2=total["olean_GiB"]<2)
    import numpy as np
    result = dict(verdict="GO" if all(gate.values()) else "NO-GO",gate=gate,
        target=str(TARGET),source=BENCH["source"],seed=BENCH["seed"],
        sampling_unit="Intact subtree. DFS with child 1 first, stop at <=96 leaves. Random(seed).choice once per consecutive block of five frontier roots, including the last partial block. All nodes within selected roots.",
        certificate=dict(proposal="Parent c_i=(1+beta/hi_i^2)/4. Refit K,s from one descendant or analytic seed. Average opposing corner secants for u,v. Sample angles only to propose intercepts.",
            exact="For D=x^2+y^2-2xyt and Y=m+ux+vy-g*t+B*(3t^2-1), prove (x^2+y^2+beta)^2-D*Y^2>=0. Degree (4,4) radial Bernstein coefficients each certified on [-1,1] by degree 3 or 5 integer Bernstein subdivision. Then use exact radial minima.",
            merge="Try outer, triangle, direct-child Gram, then p12. Replace whole certified boxes recursively, retaining both child results on failure. No cuts across sampled roots.",
            witness_file="merges.json.gz", witness_encoding="path -> [tier, bound, payload]. p12 payload = [U,V donor path or null, [K,s], ten [u,v,m]]. Gram payload = donor path."),
        slice=counts,original_replay=replay,selected_replay=checked,
        baseline_unrestricted=dict(leaves=base["slice_leaves"],p12=base["retained_p12"]),
        projected_full_tree=projection,proxy_inputs=calibration,
        reproduce=dict(python=platform.python_version(),numpy=np.__version__,
            cwd="probes/stage4_li5_corner_probe",env={"OPENBLAS_NUM_THREADS":"2","OMP_NUM_THREADS":"2","CUDA_VISIBLE_DEVICES":""},
            commands=["python3 -B "+f+".py" for f in ("forest","merge","costs","results")],
            results_seconds=round(time.monotonic()-start,3)))
    (HERE/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    print(result["verdict"],gate,checked,total)


if __name__ == "__main__":
    main()
