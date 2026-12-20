"""Reconstruct bench_compact_li5.slice_counts(forest=True) and replay original leaves."""
import json
import math
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import random
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "li5_p2_breakthrough"
sys.path.insert(0, str(BASE))
import li5_geometry_p2 as geo
from finish_li5_cert import box_for_prefix
from replay_li5_exact import verify_chunk

BENCH = json.loads((BASE / "bench_compact_results.json").read_bytes())
TIERS = tuple(BENCH["tiers"])
TARGET = Q(BENCH["target"])


def sample():
    data = json.loads((BASE / BENCH["source"]).read_bytes())
    splits = data["splits"]
    records = {p: (k, w) for p, k, w in data["records"]}
    if (Q(data["target"]) != TARGET or TARGET != geo.TARGET or Q(data["max_r"]) != geo.MAX_R
            or data["status"] != "certified" or data["fails"] or data["unvisited"]
            or len(records) != len(data["records"]) or len(records) != data["leaves"]
            or Counter(k for k, w in records.values()) != BENCH["tiers"]
            or len(splits)+1 != len(records) or splits.keys() & records.keys()):
        raise ValueError("inconsistent source tree")
    sizes = dict.fromkeys(records, 1)
    for p in sorted(splits, key=len, reverse=True):
        sizes[p] = sizes[p+"0"] + sizes[p+"1"]
    if sizes[""] != len(records):
        raise ValueError("unreachable records")
    stack, frontier = [""], []
    while stack:
        p = stack.pop()
        if sizes[p] <= 96:
            frontier.append(p)
        else:
            stack.extend((p+"0", p+"1"))
    rng = random.Random(BENCH["seed"])
    roots = [rng.choice(frontier[i:i+5]) for i in range(0, len(frontier), 5)]
    stack = [(p, box_for_prefix(splits, p)) for p in roots]
    nodes = {}
    while stack:
        p, box = stack.pop()
        nodes[p] = box
        if p in splits:
            i, cut = splits[p]
            children = geo.split_box(box, i, None if cut is None else Q(cut))
            stack.extend((p+str(j), ch) for j, ch in enumerate(children))
    leaves = {p: records[p] for p in nodes if p in records}
    return roots, nodes, leaves, len(frontier)


@lru_cache(maxsize=8192)
def transform(lo, hi, n):
    # (1+t)^n P((lo+hi*t)/(1+t)), scaled by a common positive denominator.
    h = math.lcm(lo.denominator, hi.denominator)
    a, b = int(lo*h), int(hi*h)
    C = math.comb
    return [[sum(C(i,j)*a**(i-j)*b**j*C(n-i,k-j) for j in range(max(0,k+i-n),min(i,k)+1))
             * h**(n-i) for i in range(n+1)] for k in range(n+1)]


def positive(row, depth):
    if min(row) >= 0:
        return True
    if row[0] < 0 or row[-1] < 0 or depth == 0:
        return False
    left, right = [], []
    while row:
        left.append(row[0] << (len(row)-1))
        right.append(row[-1] << (len(row)-1))
        row = [a+b for a, b in zip(row, row[1:])]
    return positive(left, depth-1) and positive(right[::-1], depth-1)


@lru_cache(maxsize=None)
def weights(n):
    return [math.factorial(k)*math.factorial(n-k) for k in range(n+1)]


def integer_bernstein(poly, lo, hi, max_depth=8):
    # Multiply by n! / binomial(n,k) before midpoint subdivision.
    n = len(poly)-1
    denom = math.lcm(*(x.denominator for x in poly))
    coeffs = [x.numerator*(denom//x.denominator) for x in poly]
    row = [sum(x*y for x,y in zip(r,coeffs))*w
           for r,w in zip(transform(lo,hi,n),weights(n))]
    return positive(row,max_depth)


def replay():
    t = time.monotonic()
    roots, nodes, leaves, frontier = sample()
    geo.bernstein_nonneg = integer_bernstein
    rows = [(nodes[p],p,k,w) for p,(k,w) in leaves.items()]
    counts, low = Counter(), None
    print(len(roots), len(nodes), len(rows), frontier, flush=True)
    for start in range(0,len(rows),1000):
        _, bound, tiers, _ = verify_chunk(rows[start:start+1000])
        counts.update(tiers)
        low = Q(bound) if low is None else min(low,Q(bound))
        print(sum(counts.values()), round(time.monotonic()-t,2), flush=True)
    info = dict(target=str(TARGET), source=BENCH["source"], seed=BENCH["seed"],
                verified_by_tier=dict(counts), minimum_bound=str(low),
                seconds=round(time.monotonic()-t,3), cpu_s=round(time.process_time(),3))
    (HERE / "replay.json").write_text(json.dumps(info,indent=2)+"\n")
    print(info, flush=True)


if __name__ == "__main__":
    replay()
