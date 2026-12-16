"""Screen unresolved rectangles by interval derivatives in log(t) and u.

Run after signed_diagnostic.py. This is an independent numerical diagnostic.
The Lean proof inventory only depends on the three verified mask families.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from pathlib import Path
from time import monotonic

import signed_diagnostic as body
from signed_diagnostic import Q, ONE, ZERO, PI, add, mul, positive, quotient


def scale(x, n):
    return x[0]*n, x[1]*n


def sub(x, y):
    return x[0]-y[1], x[1]-y[0]


def divide(x, d):
    return x[0]//d, -(-x[1]//d)


def hull(x, y):
    return min(x[0], y[0]), max(x[1], y[1])


def times_decay(x, z):
    # Retain a relative bound when a large polynomial multiplies a tiny
    # exponential. For z >= n >= 0, exp(-z) is at most 2^(-n).
    if z[0] >= 128*Q:
        n = z[0]//Q
        return min(0, x[0] >> n), max(0, -(-x[1] >> n))
    return mul(x, body.decay(z))


@lru_cache(100000)
def first_moment(x):
    # Integral of r*exp(-r*x) from 0 to 1. Positive and decreasing.
    if x == 0:
        return Q//2, Q//2
    l, h = body.exponential(x)
    a = (Q*Q-(Q+x)*h)*Q//(x*x)
    b = -((Q+x)*l-Q*Q)*Q
    return max(0, a), min(Q//2, -(-b//(x*x)))


def derivative_matrix(g, center, radius):
    # d/dlog(t) rotates each complex Gram entry by i*k/8.
    n, blocks = g
    rotated = [(k, [(-k*y, k*x) for x, y in row]) for k, row in blocks]
    dm = body.matrix((n, rotated), center, radius)
    return [[divide(z, 8) for z in row] for row in dm]


@lru_cache(6)
def terms(a, b):
    l, h = body.logarithm(a)[0], body.logarithm(b)[1]
    center = (l+h)//2
    radius = h-center
    E, Y = (body.matrix(m, center, radius) for m in body.matrices)
    dE, dY = (derivative_matrix(m, center, radius) for m in body.matrices)
    G, V = body.strip(a, b)
    radial, screened = [], []
    t = a, b
    t2 = positive(t, t)

    def append(slope, dt):
        s, pref, poly, _ = G[len(radial)]
        dp = body.herm(s, dt)[2]
        radial.append((s, pref, poly, dp, slope))

    for i, p in enumerate(body.ps):
        start = 1+7*i
        append(ZERO, [dE[start+k][0] for k in range(7)])
        append(scale(ONE, 2), dE[0][start:start+7])
        for j, q in enumerate(body.ps):
            y = positive(q, t2)
            v = body.powers(tuple(y[k]*Q//(p[k]+y[k])+k for k in range(2)))
            w = body.powers(sub(ONE, v[1]))
            dt = [ZERO]*13
            for k in range(7):
                for m in range(7):
                    r, c = start+k, 1+7*j+m
                    # v = y/(p+y), w = 1-v. Differentiate v^k w^m.
                    rate = scale(sub(scale(w[1], k), scale(v[1], m)), 2)
                    z = add(dE[r][c], mul(E[r][c], rate))
                    dt[k+m] = add(dt[k+m], mul(z, positive(v[k], w[m])))
            append(scale(w[1], 2), dt)

    pi4 = 4*PI, 4*(PI+1)
    for i, x in enumerate(body.ys):
        f = positive(x, t)
        z = quotient(positive(x, x), pi4)
        screened.append((*V[len(screened)][:3], mul(z, dY[i+1][0]), ZERO, None))
        z = quotient(positive(f, f), pi4)
        df = mul(z, add(dY[0][i+1], scale(Y[0][i+1], 2)))
        screened.append((*V[len(screened)][:3], df, f, None))
        for j, q in enumerate(body.ys):
            y = positive(q, t)
            p = positive(x, y)
            z = quotient(positive(p, p), positive(pi4, add(x, y)))
            rate = sub(scale(ONE, 2), quotient(y, add(x, y)))
            df = mul(z, add(dY[i+1][j+1], mul(rate, Y[i+1][j+1])))
            side = 1 if y[0] >= x[1] else -1 if y[1] <= x[0] else 0
            screened.append((*V[len(screened)][:3], df, y, side))
    return radial, screened


def derivatives(a, b, c, d):
    # Values and both derivatives of t*u*K. The logarithmic derivative
    # keeps a small t away from the denominators.
    u = c, d
    uu = positive(u, u)
    G, V = terms(a, b)
    w = wt = wu = ZERO
    for s, pref, poly, dp, slope in G:
        x = positive(s, uu)
        v, dz, dx = poly[0], dp[0], ZERO
        for p, q in zip(poly[1:], dp[1:], strict=True):
            dx = add(v, mul(dx, x))
            v = add(p, mul(v, x))
            dz = add(q, mul(dz, x))
        dx = sub(dx, v)
        dz = add(dz, mul(slope, add(divide(scale(v, 3), 2), mul(x, dx))))
        du = mul(scale(positive(s, u), 2), dx)
        w = add(w, mul(pref, times_decay(v, x)))
        wt = add(wt, mul(pref, times_decay(dz, x)))
        wu = add(wu, mul(pref, times_decay(du, x)))
    wu = add(w, mul(u, wu))
    wt = mul(u, wt)
    w = mul(u, w)
    for rate, diff, coeff, df, y, side in V:
        z = positive(rate, u)
        e = body.decay(z)
        if side is None:
            f = e
            ft = sub(ZERO, positive(positive(y, u), e))
            fu = sub(ZERO, positive(rate, e))
        else:
            # The pair factor is u*integral exp(-u*((1-r)*x+r*y)) dr.
            # Its derivative stays regular when the two rates coincide.
            l, h = positive(diff, u)
            p = body.phi(h)[0], body.phi(l)[1]
            j = first_moment(h)[0], first_moment(l)[1]
            if side == -1:
                j = sub(p, j)
            elif side == 0:
                j = hull(j, sub(p, j))
            f = positive(positive(e, u), p)
            ft = sub(ZERO, mul(positive(positive(e, uu), y), j))
            fu = mul(e, sub(body.decay((l, h)), positive(z, p)))
        w = add(w, mul(coeff, f))
        wt = add(wt, add(mul(df, f), mul(coeff, ft)))
        wu = add(wu, mul(coeff, fu))
    return w, wt, wu


def price_bounds(c, d):
    # The continuous linear profile is Lipschitz, including across knots.
    # Every one-sided slope in the interval is included.
    heights = [body.price(v) for v in body.points(c, d)]
    first = bisect_right(body.knots, c)-1
    last = bisect_right(body.knots, d)-1
    lo = hi = None
    for i in range(first, last+1):
        if i == len(body.knots)-1:
            l = h = 0
        else:
            y = (body.levels[i+1]-body.levels[i])*Q
            x = body.knots[i+1]-body.knots[i]
            l, h = y//x, -(-y//x)
        lo = l if lo is None else min(l, lo)
        hi = h if hi is None else max(h, hi)
    return (min(heights), max(heights)+1), (lo, hi)


def gradient(a, b, c, d):
    t, u = (a, b), (c, d)
    t2 = positive(t, t)
    t3 = positive(t, t2)
    t6 = positive(t3, t3)
    alpha = body.alpha, body.alpha
    w, wt, wu = derivatives(a, b, c, d)
    tu = positive(t, u)
    _, h1 = price_bounds(c, d)
    h2, p2 = price_bounds(*tu)
    dz = sub(scale(ONE, 3), positive(positive(alpha, u), add(scale(ONE, 3), scale(t, 4))))
    dz = add(mul(t3, dz), mul(scale(t2, 2), add(scale(w, 2), wt)))
    dz = sub(dz, mul(t6, add(scale(h2, 6), mul(tu, p2))))
    du = sub(mul(scale(t2, 2), wu), positive(positive(alpha, t3), add(ONE, t)))
    du = sub(sub(du, h1), mul(positive(t6, t), p2))
    return dz, du


def anchor(grad, l, r, width):
    # Choose the endpoint incurring the smaller mean-value error. An
    # interval of constant sign reduces the maximum to a face, at no cost.
    if grad[1] <= -grad[0]:
        return l, -(-max(0, grad[1])*width//Q)
    return r, -(-max(0, -grad[0])*width//Q)


def faces(a, b, c, d, q):
    z, u = gradient(a, b, c, d)
    w = body.logarithm(b)[1]-body.logarithm(a)[0]
    x, tx = anchor(z, a, b, w)
    y, uy = anchor(u, c, d, d-c)
    if not uy and tx:
        z = gradient(a, b, y, y)[0]
        x, tx = anchor(z, a, b, w)
    elif not tx and uy:
        u = gradient(x, x, c, d)[1]
        y, uy = anchor(u, c, d, d-c)
    ok = body.check(x, x, y, y, q+tx+uy)[0]
    return int(not tx), int(not uy), int(ok)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--output', type=Path, default=Path('build/stage7c4'))
    args = parser.parse_args()
    start = monotonic()
    body.setup(args.certificate)
    folder = args.output
    rows = (folder/'remaining_7c3.tsv').read_text().splitlines()[1:]
    prior = (folder/'diagnostic.tsv').read_text().splitlines()[1:]
    counts = Counter()
    with (folder/'faces.tsv').open('w') as out:
        print('band_index', 'box_index', 't_face', 'u_face', 'pass', sep='\t', file=out)
        for rec, old in zip(rows, prior, strict=True):
            i, j, a, b, c, d, top, rem = map(int, rec.split())
            k, l, n, _, _ = map(int, old.split())
            if (i, j) != (k, l):
                raise ValueError('different inventories')
            if n:
                continue
            result = faces(a<<97, b<<97, c<<111, d<<111, (top-rem)<<28)
            counts[result] += 1
            print(i, j, *result, sep='\t', file=out)
    print('faces', sorted(counts.items()), 'wall_s', round(monotonic()-start, 2))
