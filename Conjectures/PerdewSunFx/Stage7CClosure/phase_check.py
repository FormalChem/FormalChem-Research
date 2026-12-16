"""Integer replay of signed Lobatto panels from the compact certificate.

The archived nodal values are hints for finding Bernstein ordinates only.
The two collocations, analytic remainder and full radial expansion are
evaluated again from the integer factors and physical box coordinates.
"""
import argparse
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
import json
from math import comb, factorial, isqrt
from multiprocessing import get_context
from pathlib import Path
from time import monotonic

from adaptive_inventory import export
from signed_diagnostic import gram, fixed, LAG

B = 256
Q = 1 << B
Z = 0, 0
O = Q, Q
PI = (4591442807048218921384805199743311128454155010716 << 96,
      4591442807048218921384805199743311128454155024428 << 96)
EPS = Q >> 96


def rat(x):
    t = F(x) * Q
    return int(t // 1), int(-(-t // 1))


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def neg(x):
    return -x[1], -x[0]


def sub(x, y):
    return x[0]-y[1], x[1]-y[0]


def mul(x, y):
    a, b = x
    c, d = y
    v = a*c, a*d, b*c, b*d
    return min(v) >> B, -(-max(v) >> B)


def scale(x, k):
    if k < 0:
        return x[1]*k, x[0]*k
    return x[0]*k, x[1]*k


def down(x, k):
    return x[0]//k, -(-x[1]//k)


def div(x, y):
    a, b = x
    c, d = y
    if c <= 0:
        if d >= 0:
            raise ArithmeticError('zero denominator')
        return div(neg(x), neg(y))
    return (a << B)//(c if a < 0 else d), -((-b << B)//(d if b < 0 else c))


def pref(x):
    y = div(x, PI)
    return mul(y, (isqrt(y[0] << B), isqrt(y[1] << B)+1))


def powers(x, n):
    z = [O]
    for _ in range(n):
        z.append(mul(z[-1], x))
    return z


def isum(zs):
    a = b = 0
    for x, y in zs:
        a += x
        b += y
    return a, b


def cosine(x):
    y = down(x, 1 << 12)
    assert max(map(abs, y)) <= Q//32
    p = powers(mul(y, y), 16)
    a, b = isum(down(scale(p[j], (-1)**j), factorial(2*j)) for j in range(16))
    v = a-p[16][1], b+p[16][1]
    for _ in range(12):
        v = sub(scale(mul(v, v), 2), O)
    return max(-Q, v[0]), min(Q, v[1])


@cache
def log_unit(x):
    z = div(sub(x, O), add(x, O))
    p = powers(z, 89)
    a, b = isum(down(p[i], i) for i in range(1, 89, 2))
    return 2*a, 2*(b+2*p[89][1])


def nlog(x):
    k = x.bit_length()-1
    return sub(scale(log_unit((2*Q, 2*Q)), B-k), log_unit(rat(F(x, 1 << k))))


def phase_matrix(mat, t):
    n, blocks = mat
    x = nlog(t[1])[0], nlog(t[0])[1]
    h = [0]*(n*n)
    l = h.copy()
    for freq, rows in blocks:
        w = down(scale(x, freq), 8)
        c, s = cosine(w), cosine(sub(down(PI, 2), w))
        for j, (a, b) in enumerate(rows):
            l[j] += c[a < 0]*a+s[b < 0]*b
            h[j] += c[a >= 0]*a+s[b >= 0]*b
    return [(a >> 104, -(-b >> 104)) for a, b in zip(l, h)]


def polynomial(r, v):
    f = pref(r)
    terms = []
    for k in reversed(range(len(v))):
        z = isum(scale(v[j], LAG[j][k]) for j in range(k, len(v)))
        terms.append(mul(f, down(z, 4096)))
    return r, terms


def radial(t):
    e, y = [phase_matrix(m, t) for m in matrices]
    d = []
    tt = mul(t, t)
    for i, p in enumerate(ps):
        a = 1+7*i
        d.append(polynomial(p, [e[(a+k)*57] for k in range(7)]))
        d.append(polynomial(mul(p, tt), e[a:a+7]))
        for j, w in enumerate(ps):
            q = mul(w, tt)
            den = add(p, q)
            v = powers(div(q, den), 6)
            z = powers(div(p, den), 6)
            u = [Z]*13
            for k in range(7):
                for l in range(7):
                    h = e[57*(a+k)+1+7*j+l]
                    u[k+l] = add(u[k+l], mul(h, mul(v[k], z[l])))
            d.append(polynomial(div(mul(p, q), den), u))
    rates = ys + [mul(r, t) for r in ys]
    pi4 = scale(PI, 4)
    coeff = [mul(y[(j+1)*15 if j < 14 else j-13], div(mul(r, r), pi4))
             for j, r in enumerate(rates)]
    near = []
    for i, p in enumerate(ys):
        for j, q in enumerate(rates[14:]):
            a = mul(mul(p, p), mul(q, q))
            v = mul(y[(i+1)*15+j+1], div(a, mul(pi4, add(p, q))))
            sep = sub(q, p)
            if sep[0] <= 0 <= sep[1]:
                near.append((i, j+14, v))
            else:
                h = div(v, sep)
                coeff[i] = add(coeff[i], h)
                coeff[14+j] = sub(coeff[14+j], h)
    return t, tt, d, rates, coeff, near


def exp_ball(a, b):
    # Taylor degree 15 after reduction by 2^24. Each division adds
    # less than one unit. The last 24 downward squares use a common
    # absolute allowance, and the interval width is propagated relatively.
    if a >= 256*Q:
        return 0, 1
    z = Q
    for k in range(15, 0, -1):
        z = Q - ((z*a >> 24)//k >> B)
    for _ in range(24):
        z = z*z >> B
    hi = z + (1 << 30)
    return max(0, z - (1 << 30) - ((hi*(b-a)) >> B) - 1), hi


def value(row, u):
    t, tt, gs, rates, coeff, near = row
    c, d = mul(u, u)
    lo = hi = 0
    for (p, q), terms in gs:
        a, b = p*c >> B, -(-q*d >> B)
        if a >= 256*Q:
            # z^k exp(-z) is decreasing for z >= 256 and k <= 12.
            z = 0
            for f, g in terms:
                z = z*256 + max(-f, g)
            h = (z >> 256)+1
            lo -= h
            hi += h
            continue
        x = y = 0
        for f, g in terms:
            x = f + (x*(b if x < 0 else a) >> B)
            y = g - (-y*(a if y < 0 else b) >> B)
        left, right = exp_ball(a, b)
        lo += x*(right if x < 0 else left) >> B
        hi -= -y*(left if y < 0 else right) >> B
    ex = [exp_ball(*mul(r, u)) for r in rates]
    v = isum(mul(a, b) for a, b in zip(coeff, ex))
    for i, j, w in near:
        hull = min(ex[i][0], ex[j][0]), max(ex[i][1], ex[j][1])
        v = add(v, mul(mul(w, u), hull))
    total = add(mul((lo, hi), u), v)
    return mul(tt, add(mul(t, sub(O, mul(mul(alpha, add(O, t)), u))), scale(total, 2)))


def nodes(a, b):
    return [add(rat(a), mul(rat(b-a), x)) for x in lobatto]


def modulus(data):
    # Constant in t except for the prefactors. Norms are taken only
    # for the complex analytic continuation in the Cauchy remainder.
    poly = []
    for row in LAG:
        poly.append(down(isum(scale(exp_ball(i*Q, i*Q), (2*i)**i*abs(v))
                              for i, v in enumerate(row)), 4096))
    ec = yc = yp = 0
    ep = [[0]*8 for _ in range(8)]
    for name in ('E', 'Y'):
        for block in data['cs'][name]:
            w = fixed(block['mode']['phasor'], 3)
            inf = div(O, exp_ball(*down(scale(PI, w), 48)))
            for z, v in zip(block['v0'], block['v'], strict=True):
                def size(pair):
                    a, b = [fixed(h, 52) for h in pair]
                    return isqrt((a*a+b*b) << (2*B-104))+1
                r = size(z)
                if name == 'E':
                    rows = [[size(p) for p in line] for line in v]
                    for i, line in enumerate(rows):
                        ec += inf[1]*r*pref(ps[i])[1]*sum(x*poly[k][1] for k, x in enumerate(line))
                        for j, col in enumerate(rows):
                            ep[i][j] += inf[1]*sum(x*y*poly[k+l][1] for k, x in enumerate(line)
                                                  for l, y in enumerate(col))
                else:
                    rows = [size(p) for p in v]
                    for i, x in enumerate(rows):
                        yc += inf[1]*r*x*ys[i][1]**2
                        yp += inf[1]*x*ys[i][1]*sum(y*ys[j][1]**2 for j, y in enumerate(rows))
    return F(ec, Q**5), F(yc, 4*PI[0]*Q**4), F(yp, 4*PI[0]*Q**5), ep


def envelope(b):
    h = 3*b/2
    ec, yc, yp, ep = constants
    a = ec*(1+h**3)+yp*h*h
    for i, p in enumerate(ps):
        for j, q in enumerate(ps):
            v = min(F(p[0], Q), F(q[0], Q)*h*h)
            a += F(ep[i][j]*pref(rat(v))[1], Q**5)
    return h**3+6*h*h*yc*(1+h*h), h**3*F(alpha[0], Q)*(1+h)+6*h*h*a


def ordinates(w, top):
    # Inverse collocation is only a witness finder. Re-evaluate the
    # resulting signed polynomial with nonnegative dyadic basis bounds.
    from flint import arb_mat
    g = arb_mat([w['G96'][17*i:17*i+17] for i in range(17)])
    v = transform*g*transpose
    controls = [int((-a.mid()*2**16).ceil().unique_fmpz()) for a in v.entries()]
    assert min(controls) >= top << 12
    return controls


def grid(w, top):
    from flint import fmpz_mat
    net = fmpz_mat(17, 17, ordinates(w, top))
    x = (basis_lo*net*basis_lo.transpose()).entries()
    y = (basis_hi*net*basis_hi.transpose()).entries()
    return [(int(t) >> 176, -(-int(s) >> 176)) for s, t in zip(y, x)]


def floor_line(a, b, m, c):
    def price(x):
        i = bisect_right(knots, x)-1
        if i >= len(knots)-1:
            return 0
        return levels[i]+(levels[i+1]-levels[i])*(x-knots[i])/(knots[i+1]-knots[i])
    assert all(m*x+c <= price(x) for x in [a, b]+knots[bisect_right(knots,a):bisect_right(knots,b)])


def run(i):
    started = monotonic()
    file = json.loads((archive / names[i]).read_text())
    assert file['band'] == data['s']['bands'][i]
    a, b = map(F, (file['band']['tlo'], file['band']['thi']))
    rows = [radial(t) for t in nodes(a, b)]
    h, m = envelope(b)
    worst, passes, count = 0, 0, 0
    for _, j, A, B1, C, D, top, rem in cells[i]:
        c, d = F(C, 2**17), F(D, 2**17)
        box = file['band']['boxes'][j]
        assert [a, b, c, d] == [F(box[k]) for k in ['ta', 'tb', 'uc', 'ud']]
        assert [a*2**31, b*2**31] == [A, B1]
        p, = box['poly']
        assert not p['du'] and not p['dt'] and -F(p['c'])*2**100 == top and F(box['rem'])*2**100 == rem
        ru = max(F(7,4000), c/2)
        r = (h+m*(d+ru))*(4*((b-a)/(2*a))**17+24*((d-c)/(4*ru))**17)
        assert r+F(34, 2**96) <= F(rem, 2**100), (i, j, 'remainder')
        w = file['witnesses'][j]
        u = nodes(c, d)
        sd, yd, ss, ys0 = map(F, (w['sd'], w['yd'], w['ss'], w['ys']))
        floor_line(c, d, sd, yd)
        floor_line(a*c, b*d, ss, ys0)
        net = grid(w, top)
        radius = 0
        for k, row in enumerate(rows):
            t = row[0]
            t6 = powers(t, 6)[-1]
            slope = add(rat(sd), mul(mul(t, t6), rat(ss)))
            bias = add(rat(yd), mul(t6, rat(ys0)))
            for l, x in enumerate(u):
                y = sub(value(row, x), add(bias, mul(slope, x)))
                z = add(y, net[17*k+l])
                radius = max(radius, -z[0], z[1])
        count += 1
        passes += int(radius <= EPS)
        worst = max(worst, radius)
        if radius > EPS:
            print('miss', i, j, radius/EPS, flush=True)
    return i, passes, count, worst/EPS, round(monotonic()-started, 2)


def init(path, out):
    global data, names, matrices, ps, ys, alpha, constants, lobatto, archive, cells
    global basis_lo, basis_hi, transform, transpose, knots, levels
    from flint import arb, arb_mat, ctx, fmpq, fmpz_mat
    ctx.prec = 192
    archive = path
    export(out)
    cells = defaultdict(list)
    for line in (out/'remaining_7c8.tsv').read_text().splitlines()[1:]:
        row = tuple(map(int, line.split()))
        cells[row[0]].append(row)
    data = json.loads((path/'unpol7_stage7.json').read_text())
    names = json.loads((path/'unpol7_index.json').read_text())['witness_files']
    matrices = [gram(data['cs'][key], key == 'E') for key in ['E', 'Y']]
    ps, ys = [[rat(x) for x in data['cs'][k]] for k in ('p', 'y')]
    knots, levels = [list(map(F, data['h'][k])) for k in ['knots','values']]
    alpha = rat(data['s']['alpha'])
    constants = modulus(data)
    lobatto = [down(add(O, cosine(down(scale(PI, i), 16))), 2) for i in range(17)]
    def basis(x, k):
        return scale(mul(powers(x,k)[k], powers(sub(O,x),16-k)[16-k]), comb(16,k))
    bounds = [[basis(x,k) for k in range(17)] for x in lobatto]
    basis_lo, basis_hi = [fmpz_mat([[v[s] >> 96 if s == 0 else -(-v[s] >> 96)
                                   for v in row] for row in bounds]) for s in range(2)]
    xs = [(1+arb.cos_pi_fmpq(fmpq(i,16)))/2 for i in range(17)]
    transform = arb_mat([[comb(16,j)*x**j*(1-x)**(16-j) for j in range(17)] for x in xs]).inv()
    transpose = transform.transpose()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable Python assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--output', type=Path, default=Path('build/phase'))
    parser.add_argument('-j', type=int, choices=range(1,25), default=24)
    parser.add_argument('--bands', nargs='+', type=int)
    parser.add_argument('--limit', type=int)
    parser.add_argument('--panels', action='store_true',
                        help='export input for the Lean numerical calibration')
    args = parser.parse_args()
    start = monotonic()
    init(args.archive, args.output)
    order = args.bands or [58, 75, 100, 125, 132] + sorted(set(cells)-{58,75,100,125,132})
    if args.limit:
        cells = {k: v[:args.limit] for k, v in cells.items()}
    if args.panels:
        for i in order:
            file = json.loads((archive / names[i]).read_text())
            assert file['band'] == data['s']['bands'][i]
            with (args.output / f'panel{i:03}.txt').open('w') as dst:
                print(*cells[i][0][2:4], file=dst)
                for _, j, a, b, c, d, top, rem in cells[i]:
                    w = file['witnesses'][j]
                    values = ordinates(w, top)
                    assert max(values) < 2**160
                    words = [sum(v << (160*l) for l, v in enumerate(values[k:k+17]))
                             for k in range(0, 289, 17)]
                    prices = [v for key in ('sd','yd','ss','ys') for v in rat(w[key])]
                    print(c, d, top, *prices, *words, file=dst)
        raise SystemExit(0)
    with get_context('fork').Pool(args.j) as pool:
        total = good = complete = 0
        for row in pool.imap_unordered(run, order):
            print(*row, flush=True)
            total += row[2]
            good += row[1]
            complete += int(row[1] == row[2])
        print('complete', complete, len(order), 'leaves', good, total, 'seconds', round(monotonic()-start,2))
