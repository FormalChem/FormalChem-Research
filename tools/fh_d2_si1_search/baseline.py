"""Cross-check the production oracle and both LP formulations on small graphs."""
from collections import Counter
from itertools import combinations, permutations, product
from multiprocessing import Pool
from random import Random
from time import monotonic
import json

from exact import classify, counts, require, solve_lp
from trees import arcs, edmonds, enumerate_row, pair_swap, support


def pair_free(rows):
    n = len(rows)
    allowed = {(r, s): [sum(1 << j for j, b in enumerate(rows[s])
                             if not pair_swap(a, b, r, s)) for a in rows[r]]
               for r, s in combinations(range(n), 2)}

    def visit(prefix, masks):
        if not masks:
            yield prefix
            return
        r = len(prefix)
        remaining = masks[0]
        while remaining:
            bit = remaining & -remaining
            remaining -= bit
            i = bit.bit_length()-1
            tail = [mask & allowed[r, s][i] for s, mask in enumerate(masks[1:], r+1)]
            if all(tail):
                yield from visit(prefix+(rows[r][i],), tail)
    yield from visit((), [(1 << len(row))-1 for row in rows])


def compare_oracle(f, rng):
    edges = support(f)
    n = len(f)
    weights = {e: rng.randrange(-2, 3) for e in edges}
    for r, t in enumerate(f):
        row = enumerate_row(n, edges, r)
        row.sort(key=lambda p: (-sum(weights[e] for e in arcs(p)), p))
        for ban in (None, t):
            best = next((p for p in row if p != ban), None)
            require(best == edmonds(n, weights, r, ban), "oracle mismatch")


def check_k4(batch):
    start, families = batch
    rng = Random(start)
    c = Counter()
    for f, unique in families:
        compare_oracle(f, rng)
        result, _ = classify(K4, f)
        require((result == "dominant") == unique, "K4 mismatch")
        c[result] += 1
    return c


def check_strict(f):
    require("ell" in solve_lp(f), "pair-free K5 family is not dominant")
    return 1


def compare_lp(f):
    compare_oracle(f, Random(str(f)))
    a = solve_lp(f)
    b = solve_lp(f, exhaustive=True)
    require(("ell" in a) == ("ell" in b), "LP mismatch")
    return "dominant" if "ell" in a else "nondominant"


K4 = sorted(permutations(range(4), 2))
K5 = sorted(permutations(range(5), 2))
K33 = [(i, j) for i, j in permutations(range(6), 2) if i//3 != j//3]
K6 = sorted(permutations(range(6), 2))


def main():
    rng = Random(20261222)
    start = monotonic()
    with Pool(16) as pool:
        rows = [enumerate_row(4, K4, r) for r in range(4)]
        keys = [tuple(sorted(counts(f).items())) for f in product(*rows)]
        freq = Counter(keys)
        inputs = [(f, freq[k] == 1) for f, k in zip(product(*rows), keys)]
        c = sum(pool.map(check_k4, [(i, inputs[i:i+128])
                                   for i in range(0, len(inputs), 128)]), Counter())
        require(c["dominant"] == 346 and c.total() == 65536, "K4 count")
        print(json.dumps(dict(graph="K4", exact=c, oracle_queries=c.total()*8,
                              elapsed=monotonic()-start)), flush=True)
        for name, n, e, samples in [("K5", 5, K5, 1000), ("K33", 6, K33, 512),
                                    ("K6", 6, K6, 128)]:
            rows = [enumerate_row(n, e, r) for r in range(n)]
            families = [tuple(rng.choice(row) for row in rows) for _ in range(samples)]
            for _ in range(samples//4):
                w = {a: rng.getrandbits(48) for a in e}
                families.append(tuple(edmonds(n, w, r) for r in range(n)))
            c = Counter(pool.map(compare_lp, families))
            print(json.dumps(dict(graph=name, lp_agreement=c, trees=list(map(len, rows)),
                                  oracle_queries=2*n*c.total(), elapsed=monotonic()-start)),
                  flush=True)
        rows = [enumerate_row(5, K5, r) for r in range(5)]
        total = sum(pool.imap_unordered(check_strict, pair_free(rows), chunksize=32))
        require(total == 21589, "K5 count")
        print(json.dumps(dict(graph="K5", pair_free_strict=total, elapsed=monotonic()-start)))


if __name__ == "__main__":
    main()
