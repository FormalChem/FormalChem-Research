"""The 160-bit arithmetic of Reflect.panelM followed by exact width powers."""
from fractions import Fraction as F
from functools import cache
from math import factorial, isqrt

from signed_diagnostic import LAG, fixed

Q = 1 << 160
ONE = Q, Q
PI = 4591442807048218921384805199743311128454155010716, 4591442807048218921384805199743311128454155024428


def rat(x):
    v = F(x)*Q
    return v // 1, -(-v // 1)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def difference(x, y):
    return max(0, x[0]-y[1]), max(0, x[1]-y[0])


def mul(x, y):
    return x[0]*y[0] >> 160, -(-x[1]*y[1] >> 160)


def div(x, y):
    assert y[0] > 0
    return x[0]*Q//y[1], -(-x[1]*Q//y[0])


def down(x, n):
    return x[0]//n, -(-x[1]//n)


def scale(x, n):
    return x[0]*n, x[1]*n


def root(x):
    return isqrt(x[0]*Q), isqrt(x[1]*Q-1)+1 if x[1] else 0


def power(x, n):
    y = ONE
    for _ in range(n):
        y = mul(y, x)
    return y


@cache
def exp_point(k):
    if k >= 128*Q:
        return 0, 1024
    a = down((k, k), 32768)
    p = [ONE]
    for _ in range(16):
        p.append(mul(p[-1], a))
    e = mul(p[-1], rat(F(17, 16*factorial(16))))
    v = [0, 0]
    for i in range(16):
        l, h = down(p[i], factorial(i))
        v[0] += -h if i % 2 else l
        v[1] += -l if i % 2 else h
    z = max(0, v[0]-e[1]), v[1]+e[1]
    for _ in range(15):
        z = mul(z, z)
    return z


def decay(x):
    return exp_point(x[1])[0], exp_point(x[0])[1]


def pref(x, minus=(0, 0)):
    # minVal carries the half-sum and half-absolute-difference separately
    # until division by pi and the last multiplication by its square root.
    p, n = div(x, PI), div(minus, PI)
    s = root(difference(p, n))
    z, w = mul(p, s), mul(n, s)
    assert z[0] >= w[1]
    return difference(z, w)


def magnitude(pair):
    x, y = (fixed(v, 52) for v in pair)
    n = (x*x+y*y) << 56
    return root((n, n))


def weights(blocks, hermite):
    rows = []
    for block in blocks:
        v = [[magnitude(z)] + [magnitude(p) for p in (sum(v, []) if hermite else v)]
             for z, v in zip(block['v0'], block['v'], strict=True)]
        w = fixed(block['mode']['phasor'], 3)
        fac = div(ONE, decay(mul(rat(F(w, 8)), down(PI, 6))))
        for i in range(1, len(v[0])):
            for j in range(len(v[0])):
                a = (0, 0)
                for row in v:
                    a = add(a, mul(row[i], row[j]))
                if a[1]:
                    rows.append((i-1, j-1, mul(fac, a)))
    return rows


class Cost:
    def __init__(self, data):
        self.p = [rat(x) for x in data['cs']['p']]
        self.y = [rat(x) for x in data['cs']['y']]
        self.alpha = rat(data['s']['alpha'])
        self.e = weights(data['cs']['E'], True)
        self.s = weights(data['cs']['Y'], False)
        self.poly = []
        for row in LAG:
            v = (0, 0)
            for k, c in enumerate(row):
                v = add(v, mul(rat(F(abs(c)*(2*k)**k, 4096)), exp_point(k*Q)))
            self.poly.append(v)

    def envelope(self, b):
        h = rat(3*b/2)
        h2, h3 = power(h, 2), power(h, 3)
        p = [pref(x) for x in self.p]
        both = []
        for x in self.p:
            row = []
            for q in self.p:
                y = mul(q, h2)
                total = add(x, y)
                gap = add(difference(x, y), difference(y, x))
                row.append(pref(down(total, 2), down(gap, 2)))
            both.append(row)
        # Only the positive upper endpoints can enter panelM's upper bound.
        ec = ep = yc = yp = 0
        for i, j, w in self.e:
            a, k = divmod(i, 7)
            if j < 0:
                ec += mul(mul(mul(w, p[a]), add(ONE, h3)), self.poly[k])[1]
            else:
                r, l = divmod(j, 7)
                ep += mul(mul(w, both[a][r]), self.poly[k+l])[1]
        pi4 = scale(PI, 4)
        for i, j, w in self.s:
            if j < 0:
                yc += div(mul(mul(w, power(self.y[i], 2)), add(ONE, h2)), pi4)[1]
            else:
                yp += div(mul(mul(w, self.y[i]), power(mul(self.y[j], h), 2)), pi4)[1]
        base = h3[1] + mul(scale(h2, 6), (0, yc))[1]
        slope = mul(mul(h3, self.alpha), add(ONE, h))[1] + mul(scale(h2, 6), (0, ec+ep+yp))[1]
        return base, slope


def remainder(a, b, c, d, env):
    base, slope = env
    r, u = rat(F(7, 4000)), rat(c/2)
    ru = down(add(add(r, u), add(difference(r, u), difference(u, r))), 2)
    m = base + mul((0, slope), add(rat(d), ru))[1]
    radius = max(F(7, 4000), c/2)
    return (F(m, Q) * (4*((b-a)/(2*a))**17 + 24*((d-c)/(4*radius))**17)
            + F(34, 2**96))
