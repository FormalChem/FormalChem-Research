"""Find factored radial and log-time certificates for the unfinished 7C-7 bands."""
from functools import lru_cache
from bisect import bisect_right
from time import monotonic
import math
import general_generate as g
from general_generate import f, s, Q, ZERO, add, mul, sub, point, ONE

def setup(path, output):
    global ys, y
    g.initialize(path, output)
    ys = s.matrices[1][1]
    y = [x[0] / Q for x in s.ys]

@lru_cache(4096)
def signed(a, b):
    """Only choose candidates here. controlY checks the full integer interval in Lean."""
    m = -math.log(a * b / Q / Q) / 16
    r = math.log(b / a) / 16
    phases = [(math.cos(k * m), math.sin(k * m), k * r) for (k, _) in ys]

    def upper(G):
        return sum(((u * c + v * z + (abs(u) + abs(v)) * h) / 2 ** 104 for ((u, v), (c, z, h)) in zip(G, phases)))
    cen = []
    ext = 0
    for j in range(14):
        C = [tuple((-sum((G[15 * i + j + 1][s] for i in range(15))) for s in range(2))) for (k, G) in ys]
        U = upper(C)
        cen.append(U * y[j] ** 3 / (4 * math.pi))
        for i in range(14):
            v = upper([G[15 * (i + 1) + j + 1] for (_, G) in ys])
            ext += max(0, v) * y[j] ** 4 * b / (4 * math.pi * (y[i] * Q + y[j] * b))
    return (cen, ext)

@lru_cache(100000)
def cap(a, b, x):
    (cen, ext) = signed(a, b)
    return max(0, math.ceil(sum((max(v, v * (1 - y[j] * x / Q)) if y[j] * x < Q else max(v, 0) for (j, v) in enumerate(cen))) + ext) + 1)

@lru_cache(50000)
def estimate(a, b, c, d):
    """Use the cheapest sufficient envelope for the scaled radius."""
    k = g.rate(b)
    h = b * d + 131071 >> 17
    v = b / Q
    e = math.ceil(47000000000.0 * v * v + 2.4e+18 * v ** 4) + 1
    options = [(k, 0, 0)]
    if 38 * Q // 1000 <= a * c >> 17 and h <= (44 * Q + 999) // 1000:
        if h <= (42 * Q + 999) // 1000:
            options.append((710 + e + 160 + math.ceil(541000000.0 * v) + 1, -1, 0))
        if 40 * Q // 1000 <= a * c >> 17:
            options.append((400 + e + 160 + math.ceil(541000000.0 * v) + 1, -2, 0))
    if a * 1186 > b * 1000 and h <= 46 * Q // 10:
        x = next((j for j in [Q // 2 ** 15, Q // 2 ** 12, Q // 2 ** 10, (5 * Q + 999) // 1000, Q] if j >= h), max(h, Q))
        q = cap(a, b, x)
        options.append(((230 if h <= (5 * Q + 999) // 1000 else 2100) + e + q, x, q))
    return min(options)

@lru_cache(20000)
def field(a, b):
    m = -math.log(a * b / Q / Q) / 16
    r = math.log(b / a) / 16
    phases = [(math.cos(k * m), math.sin(k * m), k * r) for (k, G) in ys]

    def top(G):
        return sum(((u * c + v * s + (abs(u) + abs(v)) * h) / 2 ** 104 for ((u, v), (c, s, h)) in zip(G, phases)))
    C = [top([tuple((-sum((G[15 * i + j + 1][s] for i in range(15))) for s in range(2))) for (k, G) in ys]) * q ** 3 / (4 * math.pi) for (j, q) in enumerate(y)]
    M = [[top([G[15 * (i + 1) + j + 1] for (_, G) in ys]) * q ** 3 / (4 * math.pi) for (j, q) in enumerate(y)] for i in range(14)]
    return (C, M)

def phi(u):
    if u < 1e-10:
        return 1
    return -math.expm1(-u) / u

@lru_cache(100000)
def full(a, b, c, d):
    (C, M) = field(a, b)
    l = a / Q
    r = b / Q
    L = c / 131072
    R = d / 131072
    cost = sum((max(v * phi(q * r * R), v * phi(q * l * L)) for (v, q) in zip(C, y)))

    def sec(p, x, u):
        return math.exp(-min(p, x) * u) * phi(abs(p - x) * u)
    for (i, p) in enumerate(y):
        for (j, q) in enumerate(y):
            w = M[i][j]
            cost += w * (q * r / (p + q * r) * sec(p, q * l, L) if w > 0 else q * l / (p + q * l) * sec(p, q * r, R))
    return cost

def rates(i, a, b, c, d):
    # Keep an inexpensive shared bound if possible. Only the tightest
    # endpoint panels require evaluation of every confluent quotient.
    price = estimate(a, b, c, d)
    yield (*price, 0, 0)
    if i not in (52, 55, 60) or b*100 >= a*118:
        return
    x = b*d / (Q*131072)
    lo = a*c / (Q*131072)
    t = b/Q
    m = 5e9 if x <= .001 else 47e9
    e = 132 if x <= .001 else 230 if x <= .005 else 760 if lo < .17 else 145
    k = max(0, math.ceil(full(a, b, c, d)) + math.ceil(e + 2.1e17*t**4 + m*t*t) + 2)
    if k < price[0]:
        yield (k, 0, 0, c, d)


def charge(i, n, a, b, c, d, h, v):
    y = f.divide(f.dot((f.scale(x, k) for (x, k) in zip(g.edges(c, d), amplitudes(i, n, a, b)))), 1 << 48)
    if d <= 1024:
        U = (f.point(d << 111), f.ONE, (c << 111, d << 111))
        J0 = f.constant(f.ZERO)
        J1 = f.constant(f.ONE)

        def diff(x, y):
            return tuple((f.sub(l, r) for (l, r) in zip(x, y)))
        edges = [J0] + [diff(J1, f.jet_decay(f.jet_scale(U, v))) for v in s.ys] + [J1]
        dy = [diff(r, l) for (l, r) in zip(edges, edges[1:])]
        ys = [f.dot((f.mul(X[k], f.point(v << 80)) for (X, v) in zip(dy, amplitudes(i, n, a, b)))) for k in (0, 1)]
        y = f.add(ys[0], f.mul((c - d << 111, 0), ys[1]))
    T = (a, b)
    tt = f.mul(T, T)
    z = f.add(y, f.scale(f.mul(T, f.point(d << 111)), v))
    return f.mul(tt, f.sub(z, f.mul(tt, f.point(h << 31))))[1]

@lru_cache(1024)
def amplitudes(i, n, a, b):
    X = f.delta(f.table(i, n)[0], a, b)
    ans = []
    for row in g.yukawa(i, n):
        z = ZERO
        for p in reversed(row):
            z = add(p, mul(z, X))
        ans.append(z[1] * 10 ** 12 // ((12566370614359 if z[1] >= 0 else 12566370614360) << 80) + 3)
    return ans
TAIL = 1024 << 17

def search(row, n, dt=7, du=9, *, bounds=rates, sign_only=False):
    """Stop subdividing once the time and radial endpoint inequalities hold."""
    (i, j, A, B, C, D, t, e) = row
    (a, b) = (A << 97, B << 97)
    m = f.table(i, n)[0]
    q = 0 if sign_only else (t - e) << 28

    def piece(c, d, depth):
        if c < TAIL < d:
            (l, r) = (piece(c, TAIL, depth), piece(TAIL, d, depth))
            return l + r if l and r else None
        (h, idx) = (0, 0) if sign_only else g.price(a, b, c, d)
        if c >= TAIL:

            def cover(l, r, dep):
                T = (l, r)
                bias = mul(T, sub(ONE, mul(mul(point(s.alpha), add(ONE, T)), point(c << 111))))
                for rate in bounds(i, l, r, c, d):
                    k = charge(i, n, l, r, c, d, h, rate[0])
                    if mul(mul(T, T), add(bias, point(2 * k)))[1] <= -q:
                        return [(l, r, False, rate)]
                if dep:
                    x = (l + r) // 2
                    left = cover(l, x, dep - 1)
                    if left and (right := cover(x, r, dep - 1)):
                        return left + right
            ts = cover(a, b, dt)
            return [(d, h, idx, ((), 0, 0, False, ts))] if ts else None
        pivots = g.centers(c, d)
        rows = g.shift_table(i, n, pivots)
        right = s.price(c << 111) > s.price(d << 111)
        for side in [right, not right]:
            basis = g.shifted(c, d, side, pivots)
            z = f.linefloor(a, b, c, d, side, m, rows, basis)
            if z <= 0:
                continue
            base = f.contracted(rows, basis, 0)
            v = d if side else c

            def recur(l, r, depth):
                for rate in bounds(i, l, r, c, d):
                    k = charge(i, n, l, r, c, d, h, rate[0])
                    hi, end = f.time_bound(m, l, r, base, v, k)
                    if hi + q <= z << 8:
                        return [(l, r, end, rate)]
                if not depth:
                    return None
                x = (l + r) // 2
                left = recur(l, x, depth - 1)
                if left:
                    second = recur(x, r, depth - 1)
                    if second:
                        return left + second
            ts = recur(a, b, dt)
            if ts:
                return [(d, h, idx, (pivots, z, bisect_right(s.knots, c << 111) - 1, side, ts))]
        if depth and d > c + 1:
            x = (c + d) // 2
            pair = [(c, x), (x, d)]
            if right:
                pair.reverse()
            l = piece(*pair[0], depth - 1)
            if l:
                r = piece(*pair[1], depth - 1)
                if r:
                    return r + l if right else l + r
    return piece(C, D, du)

def plan(i, n, **opts):
    start = monotonic()
    data = [search(row, n, **opts) for row in g.cells[i]]
    misses = [row[1] for (row, slices) in zip(g.cells[i], data) if not slices]
    pieces = [v for slices in data if slices for (*_, v) in slices if v]
    times = [r[:2] for p in pieces for r in p[-1]]
    print(i, n, len(data), len(pieces), len(times), len(set(times)), misses, round(monotonic() - start, 2), flush=True)
    return data
