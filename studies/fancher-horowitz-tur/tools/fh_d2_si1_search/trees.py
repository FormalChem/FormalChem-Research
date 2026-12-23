"""A tree is a parent tuple, with p[root] = root. Arcs point towards the root."""
from itertools import combinations, permutations, product


def valid(p, root):
    reached = 1 << root
    for v in range(len(p)):
        seen = 0
        while not (reached >> v & 1):
            if seen >> v & 1:
                return False
            seen |= 1 << v
            v = p[v]
        reached |= seen
    return p[root] == root


def arcs(p):
    return ((v, w) for v, w in enumerate(p) if v != w)


def support(family):
    return sorted(set(e for p in family for e in arcs(p)))


def validate(edges, family):
    n = len(family)
    vertices = range(n)
    if n < 2 or any(u not in vertices or v not in vertices for u, v in edges):
        raise ValueError("invalid graph")
    for r, p in enumerate(family):
        if (len(p) != n or not set(arcs(p)) <= set(edges) or not valid(p, r)):
            raise ValueError(f"invalid tree for root {r}")
    # Existence of a tree for every root already implies strong connectivity.


def enumerate_row(n, edges, r):
    choices = [[v for u, v in edges if u == i and v != u] if i != r else [r]
               for i in range(n)]
    return [p for p in product(*choices) if valid(p, r)]


def _contract(vertices, root, edges):
    # Each edge retains its original arc identity through nested contractions.
    best = {}
    for u, v, w, tag in edges:
        if u != root and (u not in best or w > best[u][2]):
            best[u] = u, v, w, tag
    if len(best) != len(vertices) - 1:
        return None
    done = {root}
    for u in vertices:
        path = set()
        while u not in done and u not in path:
            path.add(u)
            u = best[u][1]
        if u in path:
            cycle = {u}
            v = best[u][1]
            while v != u:
                cycle.add(v)
                v = best[v][1]
            break
        done.update(path)
    else:
        return {e[3] for e in best.values()}

    contracted = []
    tails = {}
    center = max(vertices) + 1
    for u, v, w, tag in edges:
        if u in cycle:
            if v in cycle:
                continue
            tails[tag] = u
            w -= best[u][2]
            u = center
        contracted.append((u, center if v in cycle else v, w, tag))
    picked = _contract(vertices - cycle | {center}, root, contracted)
    if picked is None:
        return None
    exit_tail, = (tails[t] for t in picked if t in tails)
    return picked | {best[v][3] for v in cycle if v != exit_tail}


def edmonds(n, weights, root, exclude=None):
    """Maximum-weight in-tree with lexicographically least parents on ties.

    Integer weights. Every competitor omits at least one non-root arc of
    exclude. For separation, a secondary penalty for sharing arcs with
    exclude is cheaper than n-1 calls when only strict optimality matters.
    """
    scale = n ** n
    edges = [(u, v, w * scale - v * n ** (n - 1 - u), (u, v))
             for (u, v), w in weights.items() if u != v and u != root]
    def solve(ban):
        picked = _contract(set(range(n)), root, [e for e in edges if e[3] != ban])
        if picked is not None:
            p = list(range(n))
            for u, v in picked:
                p[u] = v
            return tuple(p)
    if exclude is None:
        return solve(None)
    return min((t for t in map(solve, arcs(exclude)) if t is not None),
               key=lambda p: (-sum(weights[e] for e in arcs(p)), p), default=None)


def pair_swap(a, b, r, s):
    diff = [i for i, (x, y) in enumerate(zip(a, b)) if i != r and i != s and x != y]
    for k in range(1, len(diff) + 1):
        for cols in combinations(diff, k):
            p, q = list(a), list(b)
            for v in cols:
                p[v], q[v] = q[v], p[v]
            if valid(p, r) and valid(q, s):
                return tuple(p), tuple(q)
    return None


def exchange(family, roots):
    """Exhaust the column permutations for these roots, pruning partial cycles."""
    n = len(family)
    a = [list(family[r]) for r in roots]
    cols = []
    for v in range(n):
        ii = tuple(i for i, r in enumerate(roots) if r != v)
        orig = tuple(a[i][v] for i in ii)
        if len(set(orig)) > 1:
            cols.append((v, ii, orig, sorted(set(permutations(orig)))))
            for i in ii:
                a[i][v] = -1

    def visit(j, changed):
        if j == len(cols):
            return tuple(map(tuple, a)) if changed else None
        v, ii, orig, choices = cols[j]
        for choice in choices:
            for i, w in zip(ii, choice):
                a[i][v] = w
                while w != -1 and w != v and w != roots[i]:
                    w = a[i][w]
                if w == v:
                    break
            else:
                result = visit(j + 1, changed or choice != orig)
                if result:
                    return result
            for i in ii:
                a[i][v] = -1
    return visit(0, False)


def small_exchange(family, k):
    for roots in combinations(range(len(family)), k):
        if k == 2:
            r, s = roots
            swap = pair_swap(family[r], family[s], r, s)
        else:
            swap = exchange(family, roots)
        if swap:
            other = list(family)
            for r, p in zip(roots, swap):
                other[r] = p
            return tuple(other)
    return None
