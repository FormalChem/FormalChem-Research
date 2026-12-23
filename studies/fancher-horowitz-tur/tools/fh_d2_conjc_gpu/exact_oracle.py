"""Exact in-arborescence pricing. An F maximum is only an upper bound for U."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod


def adjacency(n, edges):
    out = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        if not (0 <= a < n and 0 <= b < n and a != b):
            raise ValueError("expected loopless arcs on range(n)")
        out[a].append(i)
    return out


def in_trees(n, edges, root):
    """One outgoing arc per non-root. Discard functional digraphs with cycles."""
    out = adjacency(n, edges)
    vertices = [i for i in range(n) if i != root]
    for tree in product(*(out[i] for i in vertices)):
        parent = {a: edges[e][1] for a, e in zip(vertices, tree)}
        reached = {root}
        for x in vertices:
            path = set()
            while x not in reached and x not in path:
                path.add(x)
                x = parent[x]
            if x not in reached:
                break
            reached.update(path)
        else:
            yield tree


def edmonds(n, edges, root, weights):
    """Chu–Liu/Edmonds on outgoing choices. Contract one cycle at a time."""
    def solve(vertices, arcs):
        choice = {}
        for a, b, w, i in arcs:
            if a != root and (a not in choice or w > choice[a][1]):
                choice[a] = (b, w, i)
        if len(choice) != len(vertices) - 1:
            raise ValueError("root unreachable")
        done = {root}
        for x in vertices:
            path = {}
            while x not in done and x not in path:
                path[x] = len(path)
                x = choice[x][0]
            if x in path:
                cycle = set(list(path)[path[x]:])
                break
            done.update(path)
        else:
            return [i for _, _, i in choice.values()]

        node = max(vertices) + 1
        contracted, exits = [], {}
        for a, b, w, i in arcs:
            if a in cycle:
                if b in cycle:
                    continue
                exits[i] = a
                w -= choice[a][1]
                a = node
            contracted.append((a, node if b in cycle else b, w, i))
        selected = solve((vertices - cycle) | {node}, contracted)
        exit_tail, = (exits[i] for i in selected if i in exits)
        return selected + [choice[x][2] for x in cycle if x != exit_tail]

    arcs = [(a, b, weights[i], i) for i, (a, b) in enumerate(edges)]
    return tuple(sorted(solve(set(range(n)), arcs)))


def rational(values):
    if any(isinstance(x, float) for x in values):
        raise TypeError("use rational inputs, not floats")
    return tuple(map(Q, values))


def scaled(values):
    scale = lcm(*(x.denominator for x in values))
    return tuple(int(x * scale) for x in values), scale


def score(tree, d):
    return sum(d[i] for i in tree)


def energy(edges, q, v, d, family):
    g = [score(tree, d) for tree in family]
    return sum(q[i] * (v[a] - v[b]) * (g[a] + d[i])
               for i, (a, b) in enumerate(edges))


def price(edges, q, v, d):
    """Return exact u, root maxima, maximizing F family and trilinear gap for W=q."""
    q, v, d = map(rational, (q, v, d))
    n = len(v)
    if not (n >= 2 and len(edges) == len(q) == len(d) and q and min(q) > 0):
        raise ValueError("incompatible dimensions or nonpositive q")
    adjacency(n, edges)
    balance, u = [Q(0)] * n, [Q(0)] * n
    offset = Q(0)
    for i, (a, b) in enumerate(edges):
        balance[a] += q[i]
        balance[b] -= q[i]
        flow = q[i] * (v[a] - v[b])
        u[a] += flow
        offset += flow * d[i]
    if any(balance):
        raise ValueError("q is not a circulation")
    family = [edmonds(n, edges, r, [z * x for x in d]) for r, z in enumerate(u)]
    maxima = [z * score(t, d) for z, t in zip(u, family)]
    gap = offset + sum(maxima)
    if gap != energy(edges, q, v, d, family):
        raise ArithmeticError("inconsistent trilinear scores")
    return dict(u=u, maxima=maxima, offset=offset, family=family, gap=gap)


def replay(trees, edges, q, v, d, result):
    """Independent enumeration and Gibbs mean at W=q, with integer-scaled data."""
    qi, qs = scaled(q)
    di, ds = scaled(d)
    vi, vs = scaled(v)
    total, masses = Q(0), []
    for r, choices in enumerate(trees):
        u = sum(qi[i] * (vi[r] - vi[b]) for i, (a, b) in enumerate(edges) if a == r)
        scores = [score(t, di) for t in choices]
        best = max(u * s for s in scores)
        if Q(best, qs * vs * ds) != result['maxima'][r]:
            raise ArithmeticError("enumeration disagrees with Edmonds")
        weights = [prod(qi[i] for i in t) for t in choices]
        mass = sum(weights)
        masses.append(mass)
        total += best - Q(u * sum(w * s for w, s in zip(weights, scores)), mass)
    if len(set(masses)) != 1 or total / (qs * vs * ds) != result['gap']:
        raise ArithmeticError("Gibbs replay mismatch")
    return total / (qs * vs * ds)


def unique_families(trees):
    """Enumerate U by exact packed edge counts. Nonunique prefixes stay nonunique."""
    bits = len(trees).bit_length()

    codes = [[sum(1 << (bits * e) for e in t) for t in row] for row in trees]
    compat = {}
    for r, row in enumerate(codes):
        for s in range(r):
            counts = Counter(a + b for a in codes[s] for b in row)
            compat[s, r] = [set(j for j, b in enumerate(row) if counts[a + b] == 1)
                            for a in codes[s]]

    # Split the full convolution in half. Pair compatibility alone cannot
    # exclude higher-order exchanges, so count ALL decompositions at a leaf.
    k = len(trees) // 2
    suffix = Counter(map(sum, product(*codes[k:])))
    edge_count = 1 + max(e for row in trees for tree in row for e in tree)
    mask = sum(1 << (bits * e) for e in range(edge_count))

    def unique(target):
        def count(r, left):
            if r == k:
                return suffix[left]
            # A tree consumes at most one unit from any digit.
            available = left
            for i in range(1, bits):
                available |= left >> i
            available &= mask
            total = 0
            for c in codes[r]:
                if c & available == c:
                    total += count(r + 1, left - c)
                    if total > 1:
                        break
            return total
        return count(0, target) == 1

    def visit(prefix, target):
        r = len(prefix)
        if r == len(trees):
            if unique(target):
                yield prefix
            return
        choices = set(range(len(codes[r])))
        for s, j in enumerate(prefix):
            choices &= compat[s, r][j]
        for j in sorted(choices):
            yield from visit(prefix + (j,), target + codes[r][j])

    yield from visit((), 0)
