"""CPU-only probe. Run python3 probe.py OUT after python3 baseline.py > OUT/baseline.jsonl."""
import argparse
from collections import Counter
import json
from itertools import islice
import math
import multiprocessing as mp
import os
from pathlib import Path
from random import Random
from time import monotonic, process_time

from baseline import K33, K6
from exact import classify, require
from targeted import candidates, construct
from trees import enumerate_row, small_exchange, support


def petersen():
    pairs = [(i, (i+1)%5) for i in range(5)] + [(i, i+5) for i in range(5)]
    pairs += [(5+i, 5+(i+2)%5) for i in range(5)]
    return sorted(set(pairs) | {(v, u) for u, v in pairs})


def graphs():
    cube = [(i, i ^ b) for i in range(8) for b in [1, 2, 4]]
    return [
        ("K33", 6, K33, 500000),
        ("K6", 6, K6, 500000),
        ("Petersen", 10, petersen(), 200000),
        ("Q3", 8, cube, 200000),
        ("K7_sparse", 7, [(i, (i+d)%7) for i in range(7) for d in [1, 2, 6]], 200000),
        ("K7_dense", 7, [(i, j) for i in range(7) for j in range(7) if i != j], 200000),
    ]


def save(path, data):
    with path.open("x") as fp:
        json.dump(data, fp, indent=2)
        fp.write("\n")


def record(c, f, edges, folder, grid=None):
    kind, cert = classify(edges, f)
    c[kind] += 1
    c["n"] += 1
    c["support_sum"] += len(support(f))
    if grid:
        require(kind != "dominant", "grid versus LP disagreement")
        save(folder / f"grid-{os.getpid()}-{c['n']}.json",
             dict(sigma=f, solutions=grid, kind=kind, certificate=cert))
    if kind == "counterexample":
        save(folder / f"counterexample-{os.getpid()}.json", cert)
        raise ArithmeticError("independently verified counterexample saved")


def random_shard(job):
    index, shards, seed, size, folder = job
    t = process_time()
    rng = Random(seed)
    c = Counter()
    space = math.prod(map(len, ROWS))
    seen = set()
    # Disjoint residues in the mixed-radix product, sampled without replacement.
    while len(seen) < size:
        code = rng.randrange((space-1-index)//shards+1)*shards+index
        if code in seen:
            continue
        seen.add(code)
        f = []
        for row in ROWS:
            code, i = divmod(code, len(row))
            f.append(row[i])
        record(c, tuple(f), EDGES, folder)
    return c, process_time()-t


def generate(job):
    n, seed, size = job
    start = process_time()
    host = petersen() if n == 10 else None
    batch = list(islice(candidates(n, Random(seed), host), size))
    return batch, process_time()-start


def target_shard(job):
    families, folder = job
    t = process_time()
    c = Counter()
    for f in families:
        require(not small_exchange(f, 2), "pair filter mismatch")
        grid = {}
        for q in (2, 3):
            point = construct(f, q)
            if point:
                c[f"q{q}"] += 1
                grid[q] = point
        record(c, f, support(f), folder, grid)
    return c, process_time()-t


def run(out, workers, seed, scale, target_only):
    global ROWS, EDGES
    start = monotonic()
    ctx = mp.get_context("fork")
    stats = []
    tasks = graphs() + [(f"target_{n}", n, None, 12000) for n in (6, 7, 8)]
    tasks.append(("target_Petersen", 10, None, 12000))
    for graph_id, (name, n, edges, samples) in enumerate(tasks):
        if target_only and edges:
            continue
        t0 = monotonic()
        generation_cpu = 0
        cpu = process_time()
        folder = out / name
        folder.mkdir()
        samples = max(workers, samples//scale)
        base = seed + graph_id*10000
        sizes = [samples//workers + int(i < samples%workers) for i in range(workers)]
        if edges:
            EDGES = edges
            ROWS = [enumerate_row(n, edges, r) for r in range(n)]
            save(folder / "input.json", dict(edges=edges, trees=list(map(len, ROWS))))
            jobs = [(i, workers, base+i, size, folder) for i, size in enumerate(sizes)]
            solver = random_shard
        else:
            ROWS = EDGES = None
            solver = target_shard
        with ctx.Pool(workers) as pool:
            if not edges:
                # Deduplicate across workers before either grid MILP runs.
                unique = {}
                while len(unique) < samples:
                    size = (samples-len(unique))//workers + 1
                    batches = pool.map(generate, [(n, base+i, size) for i in range(workers)])
                    base += workers
                    for families, sec in batches:
                        unique.update(dict.fromkeys(families))
                        generation_cpu += sec
                families = list(unique)[:samples]
                jobs = [(families[i::workers], folder) for i in range(workers)]
            answers = pool.map(solver, jobs, chunksize=1)
        c = sum((a[0] for a in answers), Counter())
        require(c["n"] == samples == sum(c[k] for k in ("2", "3", "milp", "dominant")),
                "scan accounting")
        elapsed = monotonic()-t0
        nondom = samples-c["dominant"]
        survived = nondom-c["2"]-c["3"]
        row = dict(graph=name, vertices=n, families=samples, distinct=samples,
                   mean_support=round(c["support_sum"]/samples, 3),
                   dominant=c["dominant"], nondominant=nondom, after2=nondom-c["2"],
                   after3=survived, milp_alt=c["milp"],
                   milp_rate=c["milp"]/survived if survived else None,
                   q2_hits=None if edges else c["q2"], q3_hits=None if edges else c["q3"],
                   counterexamples=c["counterexample"], wall_s=round(elapsed, 3),
                   cpu_s=round(process_time()-cpu+generation_cpu+sum(a[1] for a in answers), 3))
        stats.append(row)
        save(folder / "stats.json", row)
        print(json.dumps(row), flush=True)
    save(out / "summary.json", dict(seed=seed, workers=workers, scale=scale, stats=stats,
                                    wall_s=monotonic()-start))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out", type=Path)
    ap.add_argument("--workers", type=int, choices=range(1, 23), default=20)
    ap.add_argument("--seed", type=int, default=20261222)
    ap.add_argument("--scale", type=int, default=1, help="divide sample sizes by this factor")
    ap.add_argument("--target-only", action="store_true")
    args = ap.parse_args()
    if args.scale <= 0:
        ap.error("scale must be positive")
    args.out.mkdir(parents=True, exist_ok=True)
    run(args.out, args.workers, args.seed, args.scale, args.target_only)
