"""Export the whole lithium tree. Run with the math-cert Python and -B.

The JSON contains the packing plan and the rational data for regeneration.
Floating point proposes planes only. Both paths through the fitter have to
pass the same exact checks, including the integer floors and angular covers.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from itertools import chain, combinations
import json
import math
from pathlib import Path
import sys
import time

# Regeneration of the Lean files only needs the standard library. Defer the
# floating-point and GMP dependencies to the offline search workers.
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "li5_p2_breakthrough"))
import bench_compact_li5 as legacy

geo = legacy.geo
TARGET = geo.TARGET
SUMMARY = HERE / "full_tree_summary.json"
GRID = 10**12
WEIGHTS = dict(p12_tensor=1, p12_legacy=7, p1_gram=2, triangle=1, outer=1)


def high_grid(box, payload):
    """Use the million grid for all remaining angular corners."""
    def quantize(x):
        if isinstance(x, list):
            return [quantize(t) for t in x]
        return None if x is None else Q(round(Q(x)*10**6), 10**6)
    return {k: quantize(v) for k, v in payload.items()}, 10**6


def source():
    splits, records = legacy.tree_data()
    if len(records) != 107964 or geo.MAX_R != 700 or TARGET != Q(77, 2):
        raise ValueError("wrong geometry input")
    # Traverse even below nodes that will subsequently be compressed.
    boxes, seeds, sizes, cuts = {}, {}, {}, {}

    def visit(path, box):
        boxes[path] = box
        if any(not 0 <= lo < hi <= 700 for lo, hi in box):
            raise ValueError(("invalid radial box", path, box))
        if path in records:
            seeds[path] = path if records[path][0] == "p12" else None
            sizes[path] = 1
            return
        axis, cut = splits[path]
        if axis not in range(5):
            raise ValueError(("axis", path))
        cut = Q(cut) if cut is not None else sum(box[axis])/2
        cuts[path] = [axis, str(cut)]
        for i, child in enumerate(geo.split_box(box, axis, cut)):
            visit(path+str(i), child)
        left, right = path+"0", path+"1"
        sizes[path] = sizes[left]+sizes[right]
        seeds[path] = min(filter(None, (seeds[left], seeds[right])), key=len, default=None)

    visit("", legacy.ROOT)
    if len(boxes) != len(splits)+len(records) or sizes[""] != len(records):
        raise ValueError("unreachable source node")
    return records, boxes, seeds, sizes, cuts


def corner_bernstein(poly, lo, hi, max_depth=8):
    # poly_add drops trailing zeros. Keep the degree-seven elevation used by
    # Legacy.checkSegment, including when the quadrupole coefficient vanishes.
    from forest import integer_bernstein
    return integer_bernstein(poly + [0]*(8-len(poly)), lo, hi, max_depth)


def original(box, kind, payload):
    if kind == "p12":
        cert, _, _, angles, lower, _ = legacy.compact_inputs(box, payload, Counter())
        # Independent exact far/near verification after adjusting intercepts.
        bound = geo.verify_p12_constc_q(box, cert)
        slopes = [Q(-3)]*5
        for (i, j), a in zip(geo.PAIRS, angles, strict=True):
            if a is None:
                _, u, v = geo.tangent_sum_q(sum(box[i])/2, sum(box[j])/2, Q(0))
                cost = geo.BETA/(box[i][1]+box[j][1])**2
                u, v = u-cost, v-cost
            else:
                _, u, v, *_ = a
            slopes[i] += u
            slopes[j] += v
        for i, s in enumerate(slopes):
            diff = geo.min_1d_q(i, *box[i], s)-lower[i]
            if diff < 0:
                raise ValueError("legacy radial floor")
            bound -= diff
        kind = "p12_legacy"
    elif kind == "p1_gram":
        subset, rows = payload
        gram = geo.gram_matrix_q(rows)
        if not (subset == sorted(set(subset)) and set(subset) <= set(range(5))
                and len(subset) >= 2 and rows and all(len(row) == 5 for row in rows)
                and all(gram[i][j] > 0 for i, j in combinations(subset, 2))
                and all(gram[i][i] == 0 for i in range(5) if i not in subset)):
            raise ValueError("invalid distance Gram support")
        bound = geo.bound_zero_barta_q(box, gram, subset)
    elif kind in ("outer", "triangle"):
        bound = geo.bound_zero_barta_q(box, outer=kind == "outer")
    else:
        raise ValueError(kind)
    if bound <= TARGET:
        raise ValueError(("nonpositive legacy slack", kind, bound))
    return [kind, payload], bound-TARGET, 0, 0


def tensor(box, dual, planes):
    from common import support
    from compact import intervals

    K, s, U, V = dual
    constant, angular = support.field(box, dual)
    slopes = [Q(-3)]*5
    radii = list(chain.from_iterable(box))
    coeffs = K + s + list(chain.from_iterable(planes+U+V))
    d = math.lcm(*(x.denominator for x in radii))
    W = math.lcm(*(x.denominator for x in coeffs))
    values = [int(x*W) for x in coeffs]
    codes, segments, bits = [], 0, 0
    for k, ((i, j), plane, ang) in enumerate(zip(geo.PAIRS, planes, angular, strict=True)):
        u, v, m = plane
        constant += m
        slopes[i] += u
        slopes[j] += v
        if not support.valid_pair(box[i], box[j], *plane, *ang):
            raise ValueError(("pair_failure", k))
        # The gcd in Tensor.checkPair leaves exactly this common denominator.
        q = math.lcm(W, *(x.denominator for x in ang))
        u, v, m, g, b = (int(x*q) for x in (*plane, *ang))
        x, y, r = 2*int(sum(box[i])*d), 2*int(sum(box[j])*d), 4*d
        P = (abs(m)*r+abs(u)*x+abs(v)*y+(abs(g)+4*abs(b))*r)*1024**2
        bound = ((2*(x*x+y*y)+5*r*r)*q*1024**2)**2*1024+4*(x+y)**2*1024*P**2
        bits = max(bits, bound.bit_length())
        if bits >= 384:
            raise ValueError(("overflow_pairs", k, bits))
        code, n = intervals(box, plane, ang, k, d, W)
        codes.append(code)
        segments += n
    floors = [math.floor(GRID*geo.min_1d_q(i, *box[i], v)) for i, v in enumerate(slopes)]
    slack = constant + Q(sum(floors), GRID)-TARGET
    if slack <= 0:
        raise ValueError(("scalar_failure", slack))
    if any(not -(1 << 63) <= a < 1 << 63 for a in values+floors+[int(x*d) for x in radii]):
        raise ValueError("signed word overflow")
    return ["p12_tensor", W, len(U), len(V), values, codes, floors], slack, bits, segments


def attempt(batch):
    # One batch of the current frontier. Never search below an accepted box.
    from common import propose, support
    from merge import basic
    from optimize import optimize, score

    legacy.input_grid = high_grid
    geo.bernstein_nonneg = corner_bernstein
    answers, jobs, seeds = [], [], []
    for p, box, record, grams, payload in batch:
        if record:
            answers.append((p, original(box, *record), "retained"))
            continue
        simple = basic(box, grams)
        if simple:
            kind, _, donor = simple
            answers.append((p, original(box, kind, dict(grams).get(donor)), "basic"))
            continue
        seed = geo.decode_cert(payload) if payload else None
        seeds.append(tuple(seed[k] for k in ("K", "s", "U", "V")) if seed else None)
        jobs.append((p, box))
    if not jobs:
        return answers
    candidates = propose.candidates([box for p, box in jobs], seeds)
    for (p, box), (dual, planes) in zip(jobs, candidates, strict=True):
        # Keep the unmodified secants as the regularization centre of the LP.
        adjusted = planes.copy()
        if support.certify(box, dual, adjusted) is not None:
            answers.append((p, tensor(box, dual, adjusted), "secant"))
            continue
        _, refit = optimize(box, dual, planes)
        result = None
        if refit:
            excess, ang = score(box, dual, refit)
            if excess > 0:
                loss = Q(excess*10**7//11, 10**7)
                refit = [(u, v, m-loss) for u, v, m in refit]
                if all(support.valid_pair(box[i], box[j], *P, *A)
                       for (i, j), P, A in zip(geo.PAIRS, refit, ang, strict=True)):
                    result = tensor(box, dual, refit)
        answers.append((p, result, "lp" if result else "split"))
    return answers


def compress(records, boxes, seeds, workers):
    def job(p):
        grams = [(q, records[q][1]) for q in (p+"0", p+"1")
                 if q in records and records[q][0] == "p1_gram"]
        seed = records[seeds[p]][1] if seeds[p] else None
        return p, boxes[p], records.get(p), grams, seed

    methods, minima, leaves = Counter(), {}, {}
    bits = segments = 0
    pending = [""]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        while pending:
            batch = min(24, max(1, math.ceil(len(pending)/(2*workers))))
            jobs = ([job(p) for p in pending[i:i+batch]] for i in range(0, len(pending), batch))
            frontier = []
            for results in pool.map(attempt, jobs):
                for p, result, method in results:
                    methods[method] += 1
                    if result is None:
                        frontier.extend((p+"0", p+"1"))
                    else:
                        leaf, slack, width, count = result
                        leaves[p] = leaf
                        minima[leaf[0]] = min(minima.get(leaf[0], slack), slack)
                        bits = max(bits, width)
                        segments += count
            print(f"depth={len(pending[0])} leaves={len(leaves)} pending={len(frontier)}",
                  flush=True)
            pending = frontier
    # These are the retained certificates only. Each failing pair, overflowing
    # bound or nonpositive floor margin aborts before any export can be written.
    checks = dict(overflow_pairs=0, pair_failure=0, scalar_failure=0,
                  checked_leaves=len(leaves), tensor_pairs=sum(len(row[5]) for row in leaves.values()
                                                               if row[0] == "p12_tensor"),
                  max_bound_bits=bits, angular_segments=segments,
                  minslack=str(min(minima.values())), minslack_by_class={k:str(v) for k,v in minima.items()})
    return leaves, methods, checks


def weight(counts):
    return sum(WEIGHTS[k]*v for k, v in counts.items())


def pack(leaves, cuts, sizes, k, limit):
    stats, splits, roots = {}, {}, []

    def count(p):
        if p in leaves:
            stats[p] = Counter([leaves[p][0]])
        else:
            splits[p] = cuts[p]
            stats[p] = count(p+"0")+count(p+"1")
        return stats[p]

    def cut(p):
        if stats[p].total() <= limit and weight(stats[p]) <= 72:
            roots.append(p)
        else:
            cut(p+"0")
            cut(p+"1")

    counts = count("")
    cut("")
    if (counts.total() != len(leaves) or len(splits)+1 != len(leaves)
            or sum(sizes[p] for p in leaves) != sizes[""] or len(roots) < k):
        raise ValueError("incomplete partition")
    bins = [dict(roots=[], weight=0, counts=Counter()) for _ in range(k)]
    for p in sorted(roots, key=lambda p: (-weight(stats[p]), p)):
        bucket = min(bins, key=lambda b: b["weight"])
        bucket["roots"].append(p)
        bucket["weight"] += weight(stats[p])
        bucket["counts"].update(stats[p])
    # Calibrate with a mixed shard close to the global class proportions.
    def deviation(b):
        return sum((k*b["counts"][t]/n-1)**2 for t, n in counts.items())
    bins.sort(key=deviation)
    for b in bins:
        b["roots"].sort()
        b["leaves"] = b["counts"].total()
    return dict(counts=counts, compressed_leaves=len(leaves), compressed_splits=len(splits),
                covered_source_leaves=sum(sizes[p] for p in roots), subtrees=len(roots),
                max_subtree_leaves=max(stats[p].total() for p in roots),
                max_subtree_weight=max(weight(stats[p]) for p in roots),
                weights=WEIGHTS, K=k, shards=bins), splits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--shards", type=int, default=32)
    parser.add_argument("--limit", type=int, default=48)
    args = parser.parse_args()
    if args.workers < 1 or not 1 <= args.limit or not 1 <= args.shards:
        parser.error("all counts must be positive")
    start = time.monotonic()
    records, boxes, seeds, sizes, cuts = source()
    print("source leaves", len(records), flush=True)
    leaves, methods, checks = compress(records, boxes, seeds, args.workers)
    plan, splits = pack(leaves, cuts, sizes, args.shards, args.limit)
    info = dict(source=legacy.old.DATA.name, source_leaves=len(records),
                source_counts=Counter(k for k, _ in records.values()),
                root=[["0", "700"]]*5, target=str(TARGET), methods=methods,
                checks=checks, **plan)
    print(json.dumps({k:v for k,v in info.items() if k != "shards"}, indent=2))
    with SUMMARY.open("w") as out:
        out.write(json.dumps(info, indent=2)[:-2])
        # Keep one record per line. The generator needs no optimizer or source tree.
        for name, data in (("splits", splits), ("leaves", leaves)):
            out.write(',\n  "'+name+'": {\n')
            out.write(",\n".join("    "+json.dumps(p)+": "+json.dumps(data[p], separators=(",", ":"))
                                  for p in sorted(data)))
            out.write("\n  }")
        out.write("\n}\n")
    print("elapsed", time.monotonic()-start)


if __name__ == "__main__":
    main()
