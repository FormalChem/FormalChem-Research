"""Exact SI-1 decisions. SciPy/HiGHS proposes witnesses only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import warnings

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix

from trees import (arcs, edmonds, enumerate_row, small_exchange,
                   support, valid, validate)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def counts(f):
    return Counter(e for t in f for e in arcs(t))


def farkas(f, terms):
    """Verify a positive dependence, normalize and complete with original trees."""
    mass = Counter()
    changes = Counter()
    for r, t, c in terms:
        require(c > 0 and t != f[r] and valid(t, r), "invalid Farkas term")
        mass[r] += c
        for v, w in enumerate(t):
            if f[r][v] != w:
                changes[v, w] += c
                changes[v, f[r][v]] -= c
    require(mass and not any(changes.values()), "nonzero Farkas residual")
    factor = max(mass.values())
    x = [Counter({e: Fraction(1) - mass[r] / factor for e in arcs(p)})
         for r, p in enumerate(f)]
    normalized = []
    for r, t, c in terms:
        normalized.append((r, t, c / factor))
        for e in arcs(t):
            x[r][e] += c / factor
    return {"lambda": [(r, t, str(c)) for r, t, c in normalized],
            "x": [[[u, v, str(a)] for (u, v), a in sorted(row.items()) if a]
                  for row in x]}


def opposite_cuts(f):
    """Two individually feasible one-arc cuts with opposite normals prove γ*=0."""
    for r, s in combinations(range(len(f)), 2):
        a, b = f[r], f[s]
        for v, (x, y) in enumerate(zip(a, b)):
            if v == r or v == s or x == y:
                continue
            p = a[:v] + (y,) + a[v+1:]
            if valid(p, r):
                q = b[:v] + (x,) + b[v+1:]
                if valid(q, s):
                    return [(r, p, Fraction(1)), (s, q, Fraction(1))]
    return None


def separate(f, weights):
    # Penalizing agreement breaks primary ties against sigma. Integer scores
    # differ by >= 1 so n times the primary score dominates the penalty.
    n = len(f)
    for r, p in enumerate(f):
        w = {(u, v): n * z - int(p[u] == v) for (u, v), z in weights.items()}
        t = edmonds(n, w, r)
        require(t is not None and valid(t, r), "oracle returned no tree")
        if t != p:
            yield r, t


def solve_lp(f, exhaustive=False):
    """Cap γ at 1, with unrestricted ell. Homogeneity leaves only optima 0 and 1."""
    edges = support(f)
    cut = {}
    if exhaustive:
        for r, p in enumerate(f):
            for t in enumerate_row(len(f), edges, r):
                if p != t:
                    cut[r, t] = None
    weights = dict.fromkeys(edges, 0)
    while True:
        if not exhaustive:
            violated = list(separate(f, weights))
            if not violated:
                return {"ell": [[*e, w] for e, w in weights.items()]}
            require(any(k not in cut for k in violated), "LP failed strict recheck")
            cut.update(dict.fromkeys(violated))
        if not cut:
            return {"ell": [[*e, 0] for e in edges]}
        matrix = [[int(t[u] == v) - int(f[r][u] == v) for u, v in edges] + [1]
                  for r, t in cut]
        result = linprog([0]*len(edges) + [-1], A_ub=matrix, b_ub=np.zeros(len(cut)),
                         bounds=[(None, None)]*len(edges) + [(None, 1)],
                         method="highs", options={"threads": 1})
        require(result.success, result.message)
        if result.x[-1] < 0.5:
            terms = [(r, t, Fraction(float(-a)).limit_denominator(10**7))
                     for (r, t), a in zip(cut, result.ineqlin.marginals) if a < -1e-10]
            return farkas(f, terms)
        weights = {e: round(float(a) * 10**6) for e, a in zip(edges, result.x)}
        if exhaustive:
            require(all(sum(weights[e] for e in arcs(f[r])) >
                        sum(weights[e] for e in arcs(t)) for r, t in cut),
                    "enumerated strict recheck failed")
            return {"ell": [[*e, w] for e, w in weights.items()]}


def integer_program(nvars, rows, upper=1):
    """Each row is (sparse coefficient dictionary, lower, upper)."""
    i, j, a = [], [], []
    lb, ub = [], []
    for row, lo, hi in rows:
        i.extend([len(lb)] * len(row))
        j.extend(row.keys())
        a.extend(row.values())
        lb.append(lo)
        ub.append(hi)
    matrix = coo_matrix((a, (i, j)), shape=(len(lb), nvars)).tocsc()
    result = milp(np.zeros(nvars), integrality=1, bounds=Bounds(0, upper),
                  constraints=LinearConstraint(matrix, lb, ub), options={"threads": 1})
    if result.status == 2:
        return None
    require(result.success, result.message)
    ans = [round(float(v)) for v in result.x]
    require(all(0 <= a <= b for a, b in zip(ans, np.broadcast_to(upper, nvars))) and
            all(lo <= sum(row[k]*ans[k] for k in row) <= hi for row, lo, hi in rows),
            "integer residual")
    return ans


def alternative(f):
    """Binary parent assignment with a strictly decreasing rank on every used arc."""
    n, m = len(f), counts(f)
    keys = [(r, u, v) for r in range(n) for u, v in m if u != r]
    idx = {e: i for i, e in enumerate(keys)}
    z = len(keys)
    rows = []
    for r, p in enumerate(f):
        for u in range(n):
            if u != r:
                rows.append(({idx[r, u, v]: 1 for i, v in m if i == u}, 1, 1))
    for (u, v), a in m.items():
        rows.append(({idx[r, u, v]: 1 for r in range(n) if r != u}, a, a))
    for (r, u, v), i in idx.items():
        rows.append(({i: n, z+r*n+v: 1, z+r*n+u: -1}, -np.inf, n-1))
    rows.append(({idx[r, u, v]: 1 for r, t in enumerate(f) for u, v in arcs(t)},
                 0, n*(n-1)-1))
    ans = integer_program(z+n*n, rows, [1]*z + [n-1]*(n*n))
    if ans is None:
        return None
    other = [list(range(n)) for _ in f]
    for (r, u, v), i in idx.items():
        if ans[i]:
            other[r][u] = v
    return tuple(map(tuple, other))


def independent_recheck(f, cert):
    """Recheck Q via directed cuts, then exhaust integer assignments by root.

    Uses neither the LP oracle nor the MILP formulation. Only called on a
    putative counterexample. Stop after a second point.
    """
    n, m = len(f), counts(f)
    totals = Counter()
    moved = False
    for r, row in enumerate(cert["x"]):
        x = {(u, v): Fraction(c) for u, v, c in row}
        require(all(c > 0 and e in m for e, c in x.items()), "bad x")
        for u in range(n):
            require(sum(c for (i, _), c in x.items() if i == u) == (u != r),
                    "bad outdegree")
        for mask in range(1, 1 << n):
            if not mask >> r & 1:
                require(sum(c for (u, v), c in x.items() if (mask >> u & 1)
                            and not (mask >> v & 1)) >= 1, "bad cut")
        moved |= sum(x.get(e, 0) for e in arcs(f[r])) <= n-2
        totals.update(x)
    require(moved and totals == m, "bad nontriviality or marginals")

    def visit(r, changed):
        if r == n:
            return int(changed)
        # Independent reachability check by iterating every orbit n times.
        choices = [[r] if u == r else [v for i, v in m if i == u and m[i, v]]
                   for u in range(n)]
        for t in product(*choices):
            orbit = list(range(n))
            for _ in range(n):
                orbit = [t[i] for i in orbit]
            if orbit != [r]*n:
                continue
            m.subtract(arcs(t))
            if visit(r+1, changed or t != f[r]):
                return 1
            m.update(arcs(t))
        return 0
    require(not visit(0, False), "MILP missed a second integer solution")


def classify(edges, family, full_lp=False):
    f = tuple(map(tuple, family))
    validate(edges, f)
    initial = None if full_lp else opposite_cuts(f)
    cert = farkas(f, initial) if initial else solve_lp(f)
    if "ell" in cert:
        return "dominant", cert
    for size in (2, 3):
        other = small_exchange(f, size)
        if other:
            break
    else:
        size = "milp"
        other = alternative(f)
    if other is None:
        independent_recheck(f, cert)
        return "counterexample", dict(cert, sigma=f, edges=sorted(edges), H=support(f),
                                      m=[[*e, a] for e, a in counts(f).items()],
                                      integer_points=1)
    validate(edges, other)
    require(other != f and counts(other) == counts(f), "invalid replacement")
    return str(size), dict(cert, alternative=other)


# SciPy forwards this HiGHS option but does not list it in its public API.
warnings.filterwarnings("ignore", message="Unrecognized options detected.*threads.*")


if __name__ == "__main__":
    import json
    import sys
    problem = json.load(sys.stdin)
    print(json.dumps(classify(list(map(tuple, problem["edges"])), problem["sigma"])))
