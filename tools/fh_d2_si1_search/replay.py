"""Independently replay K6 coverage without an LP, Edmonds, or orbit weights for counting."""
from itertools import permutations, product
import gzip
import json
from pathlib import Path
import sys
from time import monotonic, process_time

import numpy as np

from trees import pair_swap


def check(condition):
    if not condition:
        raise ArithmeticError("K6 replay mismatch")


def trees(r):
    choices = [(r,) if i == r else tuple(v for v in range(6) if v != i)
               for i in range(6)]
    for t in product(*choices):
        reach = {r}
        for _ in range(5):
            reach |= {i for i, v in enumerate(t) if v in reach}
        if len(reach) == 6:
            yield t


def rename(t, perm):
    p = [0]*6
    for i, j in enumerate(t):
        p[perm[i]] = perm[j]
    return tuple(p)


def partner_masks(rows, idx):
    # For roots (0,1) decide compatibility by trying every changed subset,
    # rather than grouping pairs by their aggregate. Transport to all pairs.
    compat = np.zeros((1296, 1296), dtype=bool)
    covered = set()
    for i, t in enumerate(rows[0]):
        if i in covered:
            continue
        partners = [u for u in rows[1] if not pair_swap(t, u, 0, 1)]
        for rest in permutations(range(2, 6)):
            perm = (0, 1)+rest
            ii = idx[0][rename(t, perm)]
            if ii not in covered:
                covered.add(ii)
                compat[ii, [idx[1][rename(u, perm)] for u in partners]] = True
    check(len(covered) == 1296)

    masks = {}
    for r in range(6):
        for s in range(r+1, 6):
            p = (r, s)+tuple(v for v in range(6) if v not in (r, s))
            ix = np.argsort([idx[r][rename(t, p)] for t in rows[0]])
            iy = np.argsort([idx[s][rename(t, p)] for t in rows[1]])
            matrix = compat[np.ix_(ix, iy)]
            masks[r, s] = [int.from_bytes(a, "little")
                           for a in np.packbits(matrix, axis=1, bitorder="little")]
    return masks


def direct_count(masks, choices):
    if len(choices) == 1:
        return choices[0].bit_count()
    r = 6-len(choices)
    total = 0
    allowed = choices[0]
    while allowed:
        bit = allowed & -allowed
        allowed -= bit
        i = bit.bit_length()-1
        tail = [m & masks[r, s][i] for s, m in enumerate(choices[1:], r+1)]
        if all(tail):
            total += direct_count(masks, tail)
    return total


def run(out):
    start, cpu = monotonic(), process_time()
    rows = [list(trees(r)) for r in range(6)]
    idx = [{t: i for i, t in enumerate(row)} for row in rows]
    check(all(len(d) == 1296 for d in idx))
    masks = partner_masks(rows, idx)
    total = direct_count(masks, [(1 << 1296)-1]*6)
    print(json.dumps(dict(direct_count=total, elapsed=monotonic()-start)), flush=True)
    all_rows = np.array(rows)
    representatives = {}
    seen = set()
    weighted = 0
    with gzip.open(out / "strict.jsonl.gz", "rt") as log:
        for line in log:
            size, family, ell = json.loads(line)
            f = tuple(map(tuple, family))
            check(f not in seen)
            seen.add(f)
            if f[0] not in representatives:
                orbit = {rename(f[0], (0,)+p) for p in permutations(range(1, 6))}
                check(all(orbit.isdisjoint(a) for a in representatives.values()))
                representatives[f[0]] = orbit
            check(len(representatives[f[0]]) == size)
            weighted += size
            # Extend to all 30 arcs. An omitted arc costs more than the
            # largest possible difference between two five-edge tree scores.
            limit = max(abs(w) for u, v, w in ell)
            check(limit < 2**55)
            w = np.full((6, 6), -11*limit-1, dtype=np.int64)
            np.fill_diagonal(w, 0)
            for i, j, a in ell:
                w[i, j] = a
            scores = w[np.arange(6), all_rows].sum(axis=2)
            chosen = [idx[r][p] for r, p in enumerate(f)]
            best = scores[np.arange(6), chosen].copy()
            scores[np.arange(6), chosen] -= 1
            check(np.all(scores.max(axis=1) < best))
    check(total == weighted)
    result = dict(direct_count=total, weighted=weighted, strict_checked=len(seen),
                  scores=len(seen)*6*1296, wall_s=monotonic()-start, cpu_s=process_time()-cpu)
    with (out / "replay.json").open("x") as fp:
        json.dump(result, fp, indent=2)
    print(json.dumps(result))


if __name__ == "__main__":
    run(Path(sys.argv[1]))
