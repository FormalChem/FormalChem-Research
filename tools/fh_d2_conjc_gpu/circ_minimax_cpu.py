"""Small CPU minimax probes. Only enumeration of U tests the unique-family bound."""

import argparse
from fractions import Fraction as Q
from itertools import permutations, product
import json
from math import prod, sqrt
from pathlib import Path
from random import Random
from time import monotonic

import numpy as np

if __package__:
    from .exact_oracle import adjacency, energy, in_trees, price, replay, score, unique_families
else:
    from exact_oracle import adjacency, energy, in_trees, price, replay, score, unique_families


G58 = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (3, 0), (3, 4), (4, 1)]
H58 = [(a, (a + 1) % 5) for a in range(5)] + [(0, 2), (1, 4), (3, 0)]
EXTRA = G58 + [(2, 0)]
GRAPHS = {
    "G58": G58, "H58": H58, "intersection5": EXTRA,
    "intersection6": EXTRA + [(3, 5), (5, 3)],
    "K5": list(permutations(range(5), 2)),
    "K33": [(a, b) for a, b in permutations(range(6), 2) if (a < 3) != (b < 3)],
}


def cycles(n, edges):
    """All elementary directed cycles, canonical rotation starting at minimum vertex."""
    out = adjacency(n, edges)

    def visit(start, a, seen, path):
        for i in out[a]:
            b = edges[i][1]
            if b == start:
                yield path + (i,)
            elif b > start and b not in seen:
                yield from visit(start, b, seen | {b}, path + (i,))

    for start in range(n):
        yield from visit(start, start, {start}, ())


def circulation(m, circles, coeff):
    if len(coeff) != len(circles) or not any(coeff) or min(coeff) < 0:
        raise ValueError("need nonnegative nonzero cycle mixture")
    q = [0] * m
    for c, weight in zip(circles, coeff):
        for i in c:
            q[i] += weight
    return q


def certify_intersection(edges, trees, families):
    """Replay two independent separating linear forms on every member of U."""
    n = len(trees)
    w = [2, 1, 2, 1, 1, 1, 2, 1, Q(1, 100000)] + [1] * (len(edges) - 9)
    # Lean L_n5 with a penalty for the extra arc, applied to matrix rows.
    terms = [(1, 1, -1), (1, 6, 1), (0, 6, -1), (2, 2, 1), (0, 2, -1),
             (2, 5, 1), (0, 5, -1), (4, 1, 1)] + [(r, 8, -5) for r in range(n)]
    weights = [[prod(w[i] for i in t) for t in row] for row in trees]
    value = sum(c * Q(sum(z for z, t in zip(weights[r], trees[r]) if e in t),
                      sum(weights[r])) for r, e, c in terms)
    bound = max(sum(c for r, e, c in terms if e in trees[r][f[r]]) for f in families)

    d = [-4, -4, 3, 3, 3, 0, 5, 6, -1] + [0] * (len(edges) - 9)
    u = [-9, -4, 4, 0, 9] + [0] * (n - 5)
    target = ([4, 0, 2, 2, 1, 3, 1, 4, 3] if n == 5 else
              [5, 0, 2, 3, 1, 3, 1, 5, 4, 1, 5])
    values = []
    for ts in product(*trees):
        counts = [0] * len(edges)
        for t in ts:
            for i in t:
                counts[i] += 1
        if counts == target:
            values.append(sum(x * score(t, d) for x, t in zip(u, ts)))
    best = max(sum(x * score(row[j], d) for x, row, j in zip(u, trees, f))
               for f in families)
    diff = Q(sum(values), len(values)) - best
    if value <= bound or sum(u) or diff <= 0:
        raise ArithmeticError("intersection certificate failed")
    return dict(W=w, terms=terms, A_gap=value-bound, A_bound=bound, counts=target,
                class_size=len(values), d=d, u=u, class_gap=diff, class_bound=best)


class Pool:
    def __init__(self, edges):
        self.n = n = max(max(e) for e in edges) + 1
        self.edges = edges
        self.circles = list(cycles(n, edges))
        self.trees = [list(in_trees(n, edges, r)) for r in range(n)]
        self.families = np.array(list(unique_families(self.trees)), dtype=np.int64)
        self.ids = self.families.T.copy()
        self.rows = [np.array(row) for row in self.trees]

    def scores(self, d):
        data = np.asarray(d, dtype=np.int64)
        return np.array([data[row].sum(axis=1)[idx] for row, idx in zip(self.rows, self.ids)])

    def certify(self, state):
        coeff, v, d = state
        q = circulation(len(d), self.circles, coeff)
        u = [0] * self.n
        offset = 0
        for i, (a, b) in enumerate(self.edges):
            z = q[i] * (v[a] - v[b])
            u[a] += z
            offset += z * d[i]
        # Integer search only. The Fraction replay below is the final decision.
        bound = max(map(abs, d)) * (self.n-1)
        if abs(offset) + max(1, sum(map(abs, u))) * max(1, bound) >= 2**62:
            raise OverflowError("integer search range")
        g = self.scores(d)
        vals = np.asarray(u, dtype=np.int64) @ g + offset
        j = int(vals.argmax())
        raw = int(vals[j])
        f = price(self.edges, q, v, d)
        replay(self.trees, self.edges, q, v, d, f)
        family = [row[i] for row, i in zip(self.trees, self.families[j])]
        if raw != energy(self.edges, q, v, d, family) or raw > f["gap"]:
            raise ArithmeticError("unique pricing mismatch")
        norm2 = (sum(q) * max(map(abs, d)))**2 * sum(x*x for x in v)
        return dict(coeff=coeff, q=q, v=v, d=d, F=f, U_gap=raw, U_family=family,
                    norm2=norm2, U_normalized=raw/sqrt(norm2), F_normalized=float(f["gap"])/sqrt(norm2))


def adaptive(pool, rng, deadline):
    """K5. Both sides are strongly connected, hence psi is constant on each side."""
    checked = 0
    worst = None
    while monotonic() < deadline and checked < 20000:
        coeff = [1] * len(pool.circles)
        for _ in range(1 + checked % 2):
            coeff[rng.randrange(len(coeff))] += rng.randrange(100, 5000)
        q = circulation(len(pool.edges), pool.circles, coeff)
        v = rng.sample(range(-6, 7), pool.n)
        d = [rng.randrange(-5, 6) for _ in q]
        f = price(pool.edges, q, v, d)
        u = list(map(int, f["u"]))
        left = [x > 0 for x in u]
        g = pool.scores(d)
        floor, ceiling = [], []
        for i, (a, b) in enumerate(pool.edges):
            if left[a] != left[b]:
                (ceiling if left[a] else floor).append(g[a] + d[i])
        feasible = np.max(floor, axis=0) <= np.min(ceiling, axis=0)
        vals = np.array(u) @ g + int(f["offset"])
        checked += 1
        if not feasible.any() or vals[feasible].max() < 0:
            # Repeat the cut and energy checks with Python integers.
            valid = []
            for family in pool.families:
                ts = [row[i] for row, i in zip(pool.trees, family)]
                h = [score(t, d) for t in ts]
                lo, hi = [], []
                for i, (a, b) in enumerate(pool.edges):
                    if left[a] != left[b]:
                        (hi if left[a] else lo).append(h[a] + d[i])
                if max(lo) <= min(hi):
                    valid.append(energy(pool.edges, q, v, d, ts))
            if len(valid) != feasible.sum() or (valid and max(valid) >= 0):
                raise ArithmeticError("adaptive replay mismatch")
            return dict(status="refuted", checked=checked, q=q, coeff=coeff, v=v, d=d,
                        u=u, left=left, feasible=len(valid), best=max(valid, default=None),
                        unrestricted=int(vals.max()))
        val = int(vals[feasible].max())
        worst = val if worst is None else min(worst, val)
    return dict(status="sampled", checked=checked, min_raw=worst)


def save(path, obj):
    path.write_text(json.dumps(obj, default=str, indent=2) + "\n")


def search(pool, rng, starts, steps, out, deadline):
    n, edges = pool.n, pool.edges
    groups = [[i for i, (a, _) in enumerate(edges) if a == x] for x in range(n)]
    best, minima = {}, {}
    accepted = checked = near = 0
    for restart in range(starts):
        coeff = [1 + rng.randrange(4) for _ in pool.circles]
        coeff[rng.randrange(len(coeff))] += rng.randrange(10, 500)
        v = rng.sample(range(-9, 10), n)
        d = [rng.randrange(-8, 9) for _ in edges]
        current = None
        for k in range(steps):
            if monotonic() > deadline:
                raise TimeoutError("search exceeded CPU probe budget")
            if current is not None:
                coeff, v, d = [row.copy() for row in current]
                block = rng.choice([coeff, v, d])
                i = rng.randrange(len(block))
                if block is coeff:
                    block[i] = rng.choice([1, 3, 20, 500, 10000])
                else:
                    block[i] = rng.randrange(-9, 10)
            # Remove constant v and irrelevant per-tail constants in d.
            if len(set(v)) < 2 or all(len({d[i] for i in row}) == 1 for row in groups):
                continue
            state = (coeff, [n*x-sum(v) for x in v],
                     [2*d[i]-max(d[j] for j in groups[a])-min(d[j] for j in groups[a])
                      for i, (a, _) in enumerate(edges)])
            rec = pool.certify(state)
            checked += 1
            if rec["U_gap"] < 0 or rec["F"]["gap"] < 0:
                # Python-int sweep independent of the vectorized maximum.
                independent = max(energy(edges, rec["q"], rec["v"], rec["d"],
                                         [row[i] for row, i in zip(pool.trees, family)])
                                  for family in pool.families)
                save(out / "negative.json", dict(edges=edges, witness=rec,
                                                  independent_U_gap=independent))
                if independent != rec["U_gap"]:
                    raise ArithmeticError("independent U replay mismatch")
                raise ArithmeticError("negative gap, see negative.json")
            near += rec["U_gap"]**2 * 10**10 < rec["norm2"]
            ratios = {"F_normalized": rec["F"]["gap"]**2 / rec["norm2"],
                      "U_normalized": Q(rec["U_gap"]**2, rec["norm2"])}
            # Alternate exact squared-ratio objectives across restarts.
            objective = ratios["U_normalized" if restart % 2 else "F_normalized"]
            if current is None or objective < previous:
                current = (coeff, v, d)
                previous = objective
                accepted += 1
            for key, ratio in ratios.items():
                if key not in minima or ratio < minima[key]:
                    minima[key] = ratio
                    best[key] = rec
    return dict(evaluated=checked, accepted=accepted, below_1e_5=near, minima=best)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=int, default=20261222)
    parser.add_argument("--starts", type=int, default=48)
    parser.add_argument("--steps", type=int, default=80)
    parser.add_argument("--skip-adaptive", action="store_true")
    args = parser.parse_args()
    if min(args.steps, args.starts) < 1:
        parser.error("starts and steps must be positive")
    args.output.mkdir(parents=True, exist_ok=True)
    start = monotonic()
    results = {}
    rng = Random(args.seed)
    for name, edges in GRAPHS.items():
        pool = Pool(edges)
        for sign in (-1, 0, 1):
            q = [Q(x, 7) for x in circulation(len(edges), pool.circles, [1]*len(pool.circles))]
            v = [Q(sign*i, 3) for i in range(pool.n)]
            d = [Q((i % 5)-2, i+1) for i in range(len(edges))]
            replay(pool.trees, edges, q, v, d, price(edges, q, v, d))
        result = dict(edges=edges, trees=list(map(len, pool.trees)), cycles=len(pool.circles),
                      U=len(pool.families), rational_replays=3)
        if name.startswith("intersection"):
            result["separation"] = certify_intersection(edges, pool.trees, pool.families)
        result.update(search(pool, rng, args.starts, args.steps, args.output, start + 295))
        results[name] = result
        print(name, result["U"], {k: v[k] for k, v in result["minima"].items()}, flush=True)
        if name == "K5":
            k5 = pool
    save(args.output / "circ.json", dict(seed=args.seed, starts=args.starts, steps=args.steps,
                                        seconds=monotonic()-start, graphs=results))
    if args.skip_adaptive:
        return
    start = monotonic()
    outcome = adaptive(k5, Random(args.seed + 1), start + 58)
    save(args.output / "adaptive.json", dict(seconds=monotonic()-start, **outcome))
    print(outcome)


if __name__ == "__main__":
    main()
