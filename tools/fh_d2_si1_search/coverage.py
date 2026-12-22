"""Complete pair screen using only products of two root rows.

A fiber with more than one decomposition in rows r,s cannot be unique
after any choice of the other rows. Fix root 0 and enumerate one possible
row 0 per orbit under permutations fixing 0. For each representative
enumerate ALL compatible tails (no stabilizer quotient) and multiply
the counts by the orbit size.
"""
from collections import Counter
from itertools import combinations, permutations
import gzip
import json
from math import prod
from multiprocessing import Pool
from pathlib import Path
from time import monotonic, process_time

import numpy as np

from probe import graphs
from exact import classify, require
from trees import enumerate_row


def compatible(rows, r, s):
    """One bit per admissible partner. Encode unordered parent pairs exactly."""
    n = len(rows)
    a = np.asarray(rows[r], dtype=np.uint64)
    b = np.asarray(rows[s], dtype=np.uint64)
    code = np.zeros((len(a), len(b)), dtype=np.uint64)
    require(n**(2*n) <= 2**64, "pair code overflow")
    for i in range(n):
        x, y = a[:, i, None], b[None, :, i]
        code *= n*n
        code += n*np.minimum(x, y) + np.maximum(x, y)
    # Self-parents at r and s are fixed, so equality of code is precisely
    # equality of the two-tree multiplicities, including at those vertices.
    _, index, count = np.unique(code, return_index=True, return_counts=True)
    ok = np.zeros_like(code, dtype=np.uint8)
    ok.flat[index[count == 1]] = 1
    return [int.from_bytes(row, "little")
            for row in np.packbits(ok, axis=1, bitorder="little")]


def orbits(trees, edges):
    edge_set = set(edges)
    group = []
    for perm in permutations(range(1, len(trees[0]))):
        p = (0,)+perm
        if all((p[u], p[v]) in edge_set for u, v in edges):
            group.append(p)
    remaining = set(trees)
    while remaining:
        t = min(remaining)
        orbit = set()
        for p in group:
            new = [0]*len(t)
            for i, j in enumerate(t):
                new[p[i]] = p[j]
            orbit.add(tuple(new))
        require(orbit <= remaining, "row orbit mismatch")
        remaining -= orbit
        yield trees.index(t), len(orbit)


def completions(rows, masks, prefix, tail):
    if not tail:
        yield prefix
        return
    r = len(prefix)
    allowed = tail[0]
    while allowed:
        bit = allowed & -allowed
        allowed -= bit
        i = bit.bit_length()-1
        next_tail = [m & masks[r, s][i] for s, m in enumerate(tail[1:], r+1)]
        if all(next_tail):
            yield from completions(rows, masks, prefix+(rows[r][i],), next_tail)


def check(job):
    orbit_size, f, edges = job
    start = process_time()
    kind, cert = classify(edges, f, full_lp=True)
    require(kind != "2", "pair screening mismatch")
    return orbit_size, kind, process_time()-start, (f, cert)


def run(out, workers, graph):
    name, n, edges, _ = graph
    start, cpu = monotonic(), process_time()
    rows = [enumerate_row(n, edges, r) for r in range(n)]
    orbit = list(orbits(rows[0], edges))
    require(sum(size for _, size in orbit) == len(rows[0]), "incomplete orbits")
    masks = {(r, s): compatible(rows, r, s) for r, s in combinations(range(n), 2)}
    print(json.dumps(dict(row0_orbits=orbit, elapsed=monotonic()-start)), flush=True)

    def jobs():
        for i, size in orbit:
            for f in completions(rows, masks, (rows[0][i],), [masks[0, s][i] for s in range(1, n)]):
                yield size, f, edges

    counts, checked = Counter(), Counter()
    spent = 0
    out.mkdir(parents=True, exist_ok=True)
    with Pool(workers) as pool, gzip.open(out / "strict.jsonl.gz", "xt") as log:
        for size, kind, sec, witness in pool.imap_unordered(check, jobs(), chunksize=32):
            counts[kind] += size
            checked[kind] += 1
            spent += sec
            if kind == "dominant":
                f, cert = witness
                print(json.dumps([size, f, cert["ell"]], separators=(",", ":")), file=log)
            else:
                with (out / f"{name}-{kind}-{checked[kind]}.json").open("x") as fp:
                    json.dump(witness, fp)
                if kind == "counterexample":
                    raise ArithmeticError("independently verified counterexample saved")
    result = dict(graph=name, product=prod(map(len, rows)), row0_orbits=len(orbit),
                  pair_free=counts.total(), representatives=checked, weighted=counts,
                  wall_s=monotonic()-start, cpu_s=spent+process_time()-cpu)
    with (out / "coverage.json").open("x") as fp:
        json.dump(result, fp, indent=2)
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out", type=Path)
    ap.add_argument("graph", choices=["K33", "K6", "Q3", "K7_sparse"])
    args = ap.parse_args()
    run(args.out, 18, next(g for g in graphs() if g[0] == args.graph))
