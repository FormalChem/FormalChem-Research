"""Search for small-denominator trades on pair-compatible families."""
from collections import Counter, defaultdict
from fractions import Fraction

from exact import counts, farkas, integer_program, require
from trees import arcs, enumerate_row, pair_swap, support


def construct(f, q):
    """Solve for q copies of each row with prescribed aggregate q*m.

    Each nonnegative integer column multiplicity represents copies of a
    complete in-tree. A root is active iff some copy differs from sigma.
    Force >=3 active roots and at least one genuinely fractional parent.
    Balance per arc makes all transfers at a given tail unions of cycles.
    """
    n = len(f)
    e = support(f)
    columns = [(r, t) for r in range(n) for t in enumerate_row(n, e, r)]
    by_root, by_edge, changed = defaultdict(dict), defaultdict(dict), defaultdict(dict)
    for j, (r, t) in enumerate(columns):
        by_root[r][j] = 1
        for edge in arcs(t):
            by_edge[edge][j] = 1
            if edge[1] != f[r][edge[0]]:
                changed[r, edge][j] = 1
    offset = len(columns)
    rows = [(a, q, q) for a in by_root.values()]
    rows.extend((by_edge[edge], q*m, q*m) for edge, m in counts(f).items())
    for r, a in by_root.items():
        b = {i: 1 for i in a if columns[i][1] != f[r]}
        rows.extend([(b | {offset+r: -1}, 0, q), (b | {offset+r: -q}, -q, 0)])
    rows.append(({offset+r: 1 for r in range(n)}, 3, n))
    # Indicators can be set only if between 1 and q-1 copies use this alternative arc.
    for i, a in enumerate(changed.values(), offset+n):
        rows.extend([(a | {i: -1}, 0, q), (a | {i: 1}, 0, q)])
    rows.append(({offset+n+i: 1 for i in range(len(changed))}, 1, len(changed)))
    upper = [q]*offset + [1]*(n+len(changed))
    sol = integer_program(len(upper), rows, upper)
    if sol is None:
        return None
    terms = [(r, t, Fraction(a, q)) for (r, t), a in zip(columns, sol)
             if a and t != f[r]]
    cert = farkas(f, terms)
    # Keep the original q-grid point separate from max-mass normalization.
    grid = [Counter() for _ in f]
    for (r, t), a in zip(columns, sol):
        if a:
            for edge in arcs(t):
                grid[r][edge] += a
    require(any(0 < k < q for row in grid for k in row.values()), "integral grid")
    return dict(cert, q=q, qx=[[[*e, a] for e, a in row.items()] for row in grid])


def candidates(n, rng, host=None):
    """Randomized clique search. Do not select families by an exposing normal."""
    while True:
        order = rng.sample(range(n), n)
        if host is None:
            edges = set(zip(order, order[1:]+order[:1]))
            chords = [(i, j) for i in range(n) for j in range(n)
                      if i != j and (i, j) not in edges]
            edges.update(rng.sample(chords, rng.randint(n-2, n+1)))
        else:
            # Petersen has no Hamiltonian cycle. Grow an in- and an out-tree
            # separately to obtain a strongly connected directed subgraph.
            edges = set()
            for reverse in (False, True):
                reached = {order[0]}
                while len(reached) < n:
                    edge = rng.choice([(i, j) for i, j in host
                                       if (i in reached) == reverse and
                                       (j in reached) != reverse])
                    edges.add(edge)
                    reached.update(edge)
            chords = sorted(set(host)-edges)
            edges.update(rng.sample(chords, min(len(chords), rng.randint(1, 3))))
        rows = [enumerate_row(n, sorted(edges), r) for r in range(n)]
        for row in rows:
            rng.shuffle(row)
        roots = sorted(order, key=lambda r: len(rows[r]))
        family = [None]*n
        # Bound the search for one support so it cannot monopolize a shard.
        budget = 500
        def visit(i):
            nonlocal budget
            if i == n:
                return tuple(family)
            r = roots[i]
            for t in rows[r]:
                if budget <= 0:
                    break
                budget -= 1
                if all(not pair_swap(t, family[s], r, s) for s in roots[:i]):
                    family[r] = t
                    result = visit(i+1)
                    if result:
                        return result
        f = visit(0)
        if f and len(support(f)) >= n+2:
            yield f
