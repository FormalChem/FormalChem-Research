"""Regenerate the per-band Taylor and divided-difference witnesses for 7C-5.

Pass the original unpol7_stage7.json. The output directory defaults to
build/stage7c5/generated. The Lean build uses only the checked-in sources.
The search chooses where to subdivide. Its estimates are never imported as facts.
"""
import argparse
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path
import re

import signed_diagnostic as s
from signed_diagnostic import LAG, ONE, PI, Q, ZERO, add, mul, positive, quotient
from signed_inventory import HERE, export


def initialize(certificate, output):
    global groups, gram_bounds, pN, yN, pref, pi4, pair_weights, contact_weights, columns, pr, yr, PI2lo
    s.setup(certificate)
    export(output)
    groups = defaultdict(list)
    for line in (output / "remaining_7c4.tsv").read_text().splitlines()[1:]:
        row = tuple(map(int, line.split()))
        groups[row[0]].append(row)
    src = ''.join(((HERE / (n + '.lean')).read_text() for n in ('TailTable', 'TailData', 'RadialWeights', 'InteriorGrid')))

    def tab(name, n):
        (v, w) = re.search('def ' + name + ' .*?limb (0x[0-9a-f]+) (\\d+)', src).groups()
        (v, w) = (int(v, 0), int(w))
        return [(v >> i * w) % (1 << w) for i in range(n)]
    gr = [int(y, 0) for path in sorted(HERE.glob('RefinedBatch[0-9]*.lean')) for y in re.findall('^  ⟨(0x[0-9a-f]+),', path.read_text(), re.M)]
    gram_bounds = [[(v >> 112 * j) % (1 << 112) << 288 for j in range(64)] for v in gr]
    pN = [v[0] << 224 for v in s.ps]
    yN = [v[0] << 224 for v in s.ys]
    pref = tab('prefactor', 8)
    pi4 = 4 * int(re.search('def piLo : Nat := (\\d+)', src).group(1))
    pair_weights = tab('gy', 225)
    rw = tab('radialWeight', 56 * 57)
    contact_weights = [sum((rw[(7 * i + j) * 57] << 288 for j in range(7))) for i in range(8)]
    columns = []
    for (n, gs) in s.matrices:
        for j in range(n - 1):
            v = []
            for (k, row) in gs:
                if n == 57:
                    h = j % 7
                    (x, y) = [sum((row[(1 + j - h + l) * n][p] * LAG[l][h] for l in range(h, 7))) for p in range(2)]
                else:
                    (x, y) = (w * 4096 for w in row[(j + 1) * n])
                v.append((k, x, y))
            columns.append(v)
    pr = []
    for (x, _) in s.ps:
        (a, b) = quotient((x, x), (PI, PI + 1))
        (lo, hi) = positive((a, b), (isqrt(a * Q), isqrt(b * Q) + 1))
        pr.append((lo - 1000, hi + 1000))
    yr = []
    for (x, _) in s.ys:
        (lo, hi) = quotient(positive((x, x), (x, x)), (4 * PI, 4 * (PI + 1)))
        yr.append((lo - 10, hi + 10))
    PI2lo = pi4 // 4 >> 193


scale352 = 1 << 352


def up(x, y):
    return (x * y >> 352) + 1


def dn(x, y):
    return x * y >> 352


def div(x, y):
    return (x << 352) // y + 1


@lru_cache(100000)
def taper(x):
    if x >= 260 * scale352:
        return 1
    v = (1 << 722) // ((scale352 << 18) + x) + 1
    for _ in range(18):
        v = up(v, v)
    return v


@lru_cache(3000)
def basic(i, a, b):
    """Rate and weight bounds from the existing 352-bit non-direct estimate."""
    a <<= 224
    b <<= 224
    A = dn(a, a)
    B = up(b, b)
    C = up(B, b)
    E = []
    Y = []
    P = []
    for (j, y) in enumerate(pN):
        E.append((contact_weights[j], up(pref[j], C), dn(y, A)))
        for (k, x) in enumerate(pN):
            E.append((gram_bounds[i][8 * k + j], min(pref[k], up(pref[j], C)), (dn(dn(x, y), A) << 352) // (x + up(y, up(a, a)))))
    for (j, y) in enumerate(yN):
        (l, r) = (dn(y, a), up(y, b))
        Y.append((pair_weights[j + 1], div(up(r, r), pi4), l))
        for (k, x) in enumerate(yN):
            P.append((pair_weights[15 * (k + 1) + j + 1], div(up(up(x, x), up(r, r)), dn(pi4, x + l)), min(x, l), max(0, l - x, x - r)))
    return (E, Y, P)


@lru_cache(50000)
def abscost(i, a, b, c):
    (E, Y, P) = basic(i, a, b)
    c <<= 335
    cc = dn(c, c)
    er = sum((up(w, up(v, taper(dn(f, cc) // 2))) for (w, v, f) in E))
    ys = sum((up(w, up(v, taper(dn(f, c)))) for (w, v, f) in Y))
    yp = sum((up(w, div(up(v, taper(dn(f, c))), max(scale352, dn(f2, c)))) for (w, v, f, f2) in P))
    return (er, ys, yp)


def cost(i, a, b, c, d):
    (e, y, h) = abscost(i, a, b, c)
    return (up(e, d << 335) + y + up(h, d << 335) >> 224) + 1


@lru_cache(150000)
def cosine(x):
    U = 1 << 160
    l = x >> 40
    r = -(-x >> 40)
    low = l * l // U // 2
    hi = -(-r * r // (2 * U))
    m = U
    for _ in range(4):
        m = -(-m * r // U)
    err = -(-m * -(-5 * U // 96) // U)
    (p, q, n, t) = (U - hi - err, U - low + err, 0, 0)
    for _ in range(40):
        (pp, qq) = (2 * (p * p // U + n * n // U), 2 * (-(-q * q // U) - -t * t // U))
        (nn, tt) = (U + 4 * (p * n // U), U + 4 * -(-q * t // U))
        (p, q, n, t) = (max(0, pp - tt), max(0, qq - nn), max(0, nn - qq), max(0, tt - pp))
    return (p - t >> 32, -(n - q >> 32))


@lru_cache(12000)
def logpos(a):
    U = 1 << 160

    def lp(x):
        lo = (x - U) * U // (x + U)
        hi = -(-(x - U) * U // (x + U))
        l = r = U
        c = d = 0
        for k in range(1, 90):
            l = l * lo // U
            r = -(-r * hi // U)
            if k % 2 and k < 89:
                c += l // k
                d -= -r // k
        return (c * 2, (d + 2 * r) * 2)
    x = a << 32
    N = x.bit_length() - 1
    (l, r) = lp(2 * U)
    (c, d) = lp(x * U // (1 << N))
    return (max(0, (160 - N) * l - d >> 35), max(0, -(-((160 - N) * r - c) >> 35)))


def trig(m, k):
    x = m * k << 32
    c = cosine(x)
    si = cosine(x + PI2lo)
    return (c, (-si[1] - 2 ** 76, -si[0] + 2 ** 76))


def negate(x):
    return (-x[1], -x[0])


def sub(x, y):
    return add(x, negate(y))


def scale(x, y):
    return (x[0] * y, x[1] * y) if y >= 0 else (x[1] * y, x[0] * y)


def dot(z):
    l = h = 0
    for (a, b) in z:
        l += a
        h += b
    return (l, h)


def divide(x, y):
    return (x[0] // y, -(-x[1] // y))


def point(x):
    return (x, x)


@lru_cache(None)
def table(i, n=16):
    """Center at -log(t)/8 and scale order j by 64^(-j) before packing."""
    (_, _, A, B, *_) = groups[i][0]
    (l, r) = (logpos(B << 97)[0], logpos(A << 97)[1])
    m = (l + r) // 2
    rad = r - m + 2 ** 28
    ph = {k: trig(m, k) for row in columns for (k, x, y) in row}
    rows = [[] for j in range(n)]
    for row in columns:
        rt = []
        w = 0
        for (k, x, y) in row:
            (c, u) = ph[k]
            rt.append((k, add(scale(c, x), scale(u, y)), sub(scale(c, y), scale(u, x))))
            w += (abs(x) + abs(y)) * k ** n
        e = w * rad ** n * 2 * Q // (2 ** 116 * Q ** n * factorial(n)) + 1
        for j in range(n):
            v = dot((scale(p[j % 2], k ** j) for (k, *p) in rt))
            v = divide(v, factorial(j) << 116)
            if j % 4 >= 2:
                v = negate(v)
            if j == 0:
                v = add(v, (-e, e))
            q = 1 << (32 + 6 * j)
            (lo, hi) = divide(v, q)
            rows[j].append((lo - 1, hi + 1))
    return (m, rad, rows)


def pack(row):

    def enc(k):
        h = [(1 << 111) + v[k] for v in row]
        if not all(0 <= x < 2**112 for x in h):
            raise OverflowError("Taylor coefficient")
        return hex(sum((x << 112 * i for (i, x) in enumerate(h))))
    return f'({enc(0)}, {enc(1)})'


def exp60(x):
    l = max(0, Q - (x[1] >> 60) - 1)
    r = (1 << 316) // ((Q << 60) + max(x[0], 0)) + 1
    for _ in range(60):
        l = l * l >> 128
        r = (r * r >> 128) + 1
    return (l, r)


def constant(x):
    return (x, ZERO, x)


def jet_add(x, y):
    return tuple((add(a, b) for (a, b) in zip(x, y)))


def jet_mul(x, y):
    return (mul(x[0], y[0]), add(mul(x[2], y[1]), mul(x[1], y[0])), mul(x[2], y[2]))


def jet_scale(x, y):
    return tuple((mul(a, y) for a in x))


def jet_decay(x):
    e = exp60(x[2])
    return (exp60(x[0]), mul(x[1], negate(e)), e)


@lru_cache(2000)
def radial(c, d, right):
    """Each triple is (endpoint, secant, whole interval), as in Jet."""
    u = (c << 111, d << 111)
    U = (point(u[right]), ONE, u)
    values = []
    for (p, v) in zip(s.ps, pr):
        x = jet_scale(jet_mul(U, U), p)
        h = jet_decay(jet_scale(x, point(Q // 2)))
        z = constant(ONE)
        for k in range(7):
            values.append(jet_scale(jet_mul(jet_mul(jet_mul(U, z), h), h), v))
            z = jet_mul(z, x)
    for (y, v) in zip(s.ys, yr):
        values.append(jet_scale(jet_decay(jet_scale(U, y)), v))
    return values


def delta(m, a, b):
    return (logpos(b)[0] - m, logpos(a)[1] - m)


def contracted(rows, basis, k):
    return [dot((mul(scale(x, 1 << (32 + 6 * j)), v[k]) for (x, v) in zip(row, basis))) for (j, row) in enumerate(rows)]


def linefloor(a, b, c, d, right, m, rows, basis):
    x = delta(m, a, b)
    k = ZERO
    for p in reversed(contracted(rows, basis, 1)):
        k = add(p, mul(x, k))
    t = (a, b)
    slope = mul(mul(t, t), sub(scale(k, 2), mul(mul(t, point(s.alpha)), add(ONE, t))))
    z = slope[1 - right]
    v = (d if right else c) << 111
    h = min((s.price(x) - ((x - v) * z // Q + 1) for x in s.points(c << 111, d << 111))) >> 8
    return h


def time_bound(m, a, b, base, v, k):
    t = (a, b)
    x = delta(m, a, b)
    best = None
    for end in (False, True):
        y = t[end]
        X = (sub(logpos(y), point(m)), ONE, x)
        T = (point(y), scale(t, -8), t)
        K = constant(ZERO)
        for p in reversed(base):
            K = jet_add(constant(p), jet_mul(X, K))
        bias = jet_mul(T, jet_add(constant(ONE), jet_scale(jet_add(constant(ONE), T), negate(mul(point(s.alpha), point(v << 111))))))
        result = jet_mul(jet_mul(T, T), jet_add(bias, jet_scale(jet_add(K, constant(point(k))), point(2 * Q))))
        hi = add(result[0], mul(sub(X[2], X[0]), result[1]))[1]
        best = min(best, (hi, end)) if best else (hi, end)
    return best


def fit(row, n=16, dt=14, du=17):
    """Try both time endpoints before splitting. dt and du bound bisection depth."""
    (i, j, A, B, C, D, t, e) = row
    (a, b) = (A << 97, B << 97)
    (m, _, rows) = table(i, n)
    q = (t - e) << 28

    def piece(c, d, depth):
        k = cost(i, a, b, c, d)
        right = s.price(c << 111) > s.price(d << 111)
        opts = [right]
        if s.price(c << 111) == s.price(d << 111):
            opts.append(not right)
        for side in opts:
            basis = radial(c, d, side)
            h = linefloor(a, b, c, d, side, m, rows, basis)
            if h <= 0:
                continue
            base = contracted(rows, basis, 0)
            target = (h << 8) - q
            v = d if side else c

            def recur(l, r, depth):
                (hi, end) = time_bound(m, l, r, base, v, k)
                if hi <= target:
                    return [(r, end)]
                if not depth:
                    return None
                x = (l + r) // 2
                first = recur(l, x, depth - 1)
                if first:
                    second = recur(x, r, depth - 1)
                    if second:
                        return first + second
            times = recur(a, b, dt)
            if times:
                return [(d, h, bisect_right(s.knots, c << 111) - 1, side, times)]
        if depth and d > c + 1:
            x = (c + d) // 2
            parts = [(c, x), (x, d)]
            if right:
                parts.reverse()
            one = piece(*parts[0], depth - 1)
            if one:
                two = piece(*parts[1], depth - 1)
                if two:
                    return two + one if right else one + two
    return piece(C, D, du)


def packed(c, d, b):
    data = radial(c, d, b)

    def word(i, j):
        z = []
        for row in data:
            k = row[i][j] + (1 if j else -1)
            if abs(k) >= 1 << 159:
                raise OverflowError("radial coefficient")
            z.append(k + (1 << 159))
        return hex(sum((k << 160 * l for (l, k) in enumerate(z))))
    return '⟨(' + word(0, 0) + ', ' + word(0, 1) + '), (' + word(1, 0) + ', ' + word(1, 1) + ')⟩'


def cache_text(c, d, b, rows):
    """Enclose both products using the rounded inputs from the packed cache."""
    z = packed(c, d, b)[:-1]
    data = radial(c, d, b)
    data = [[(x - 1, y + 1) for (x, y) in v] for v in data]

    def ctr(k):
        return [scale(dot((mul(scale(x, 1 << 32), v[k]) for (x, v) in zip(row, data))), 64 ** j) for (j, row) in enumerate(rows)]
    (x, y) = (ctr(k) for k in range(2))

    def pair(z):
        return f'⟨{z[0] - 1}, {z[1] + 1}⟩'
    return z + ', [' + ', '.join((f'({pair(a)}, {pair(b)})' for (a, b) in zip(x, y))) + ']⟩'


def header(imp):
    return ''.join((f'import Stage7CClosure.{x}\n' for x in imp)) + '\nnamespace Stage7C.Factored\nset_option maxHeartbeats 180000000\nset_option maxRecDepth 32768\n\n'


def grouped(i, n=16, step=4):
    (m, r, rows) = table(i, n)
    h = header(['FactoredEval'])
    for (j, row) in enumerate(rows):
        h += f'private def col{j} : Coeff := {pack(row)}\n'
    for a in range(0, n, step):
        cols = ', '.join((f'col{j}' for j in range(a, min(a + step, n))))
        h += f'\nprivate theorem group{a} : verifyRows {m} {r} {n} {a} [{cols}] = true := by decide +kernel\n'
    h += f'\ndef table{i:03} : Table := ⟨{m}, {r}, [' + ', '.join((f'col{j}' for j in range(n))) + ']⟩\n\n'
    h += f'theorem table{i:03}_ok : table{i:03}.ok = true := by\n  rw [Table.ok, Bool.and_eq_true]\n  refine ⟨by decide +kernel, ?_⟩\n'
    for a in range(0, n, step):
        h += f'  have h{a} := group{a}\n  simp only [verifyRows,Bool.and_eq_true] at h{a}\n'
    h += '  exact ' + ''.join((f'verified_cons h{a}' + '.2' * j + '.1 (' for a in range(0, n, step) for j in range(min(n - a, step)))) + 'rfl' + ')' * n + '\n\nend Stage7C.Factored\n'
    return h


def shards(i, output, n=16, chunk=4):
    v = f'{i:03}'
    w = f'table{v}'
    (_, _, rows) = table(i, n)
    schedule = {rec[1]: fit(rec, n) for rec in groups[i]}
    if not schedule or not all(schedule.values()):
        raise ValueError((i, 'unsolved cells', [j for (j, x) in schedule.items() if not x]))
    (output / f'FactoredTable{v}.lean').write_text(grouped(i, n))
    original = (HERE / f'SignedBatch{v}.lean').read_text()
    refined, index = re.search(r"^  \(refined(\d+)\[(\d+)\]", original, re.M).groups()
    head = header(['FactoredGrid', 'FactoredTable' + v, 'RefinedBatch' + refined])
    row = f"(Dyad.refined{refined}[{index}]'(by decide +kernel))"
    legs = []
    parts = []
    code = 0
    for (count, (_, j, A, B, c, d, t, e)) in enumerate(groups[i], 1):
        code += count << 144 * j
        subs = []
        for (r, h, k, right, ts) in schedule[j]:
            key = f'{i:03}_{len(legs):03}'
            side = str(right).lower()
            xs = str([tuple(x) for x in ts]).lower()
            pc = f'piece{key}'
            prefix = f'{w} {row}.2.gramBounds {A << 97} {B << 97} {c} {t - e}'
            s = f'private def data{key} : Cache := {cache_text(c, r, right, rows)}\n\n'
            s += f'def {pc} : Piece := ({r}, {h}, {k}, {side}, data{key}, {xs})\n\n'
            s += f'theorem {pc}_ok : leg {prefix} {pc} = true := by\n'
            s += '  unfold ' + pc + '\n  apply leg_ok <;> decide +kernel\n\n'
            legs.append(s)
            subs.append('remember ' + pc + '_ok')
            c = r
        parts.append('[' + ', '.join(subs) + ']')
    imports = []
    for m in range(0, len(legs), chunk):
        name = f'FactoredRadial{v}{m // chunk:02}'
        imports.append(name)
        (output / (name + '.lean')).write_text(head + ''.join(legs[m:m + chunk]) + 'end Stage7C.Factored\n')
    h = header(['FactoredStitch'] + imports)
    h += f'def batch{v} : Row :=\n  pack {w} {row} {A << 97} {B << 97} {hex(code)} [\n    ' + ',\n    '.join(parts) + ']\n\n'
    h += f'theorem batch{v}_ok : verified batch{v} = true := by\n  unfold batch{v}\n  apply pack_ok {w}_ok <;> decide +kernel\n\nend Stage7C.Factored\n'
    (output / f'FactoredBatch{v}.lean').write_text(h)
    print(i, len(parts), len(legs), len(imports))


def screen_corners(output):
    """Estimate slack at the four corners, before any Taylor or radial inflation.

    Keep the old absolute non-direct charge. This ranks candidate bands only.
    The sign of a near-zero result is not a proof of feasibility or failure.
    """
    @lru_cache(None)
    def phases(x):
        angle = s.logarithm(x)[0]
        waves = {k: s.wave(angle*k//8) for row in columns for k, _, _ in row}
        return [sum(a*waves[k][0] - b*waves[k][1] for k, a, b in row) >> 116
                for row in columns]

    @lru_cache(None)
    def basis(c):
        u = c << 111
        z = []
        for (p, _), (r, _) in zip(s.ps, pr):
            x = (u*u*p) >> 256
            v = ((u*r >> 128)*s.exponential(x)[0]) >> 128
            for _ in range(7):
                z.append(v)
                v = v*x >> 128
        for (y, _), (r, _) in zip(s.ys, yr):
            z.append(r*s.exponential(y*u >> 128)[0] >> 128)
        return z

    def slack(x, u, q):
        direct = sum(f*v for f, v in zip(phases(x), basis(u))) >> 128
        bias = (x*(Q-(s.alpha*(Q+x)*u >> 145))) >> 128
        return (s.price(u << 111)-(q << 28))*Q**2//(x*x) - bias - 2*direct

    complete = []
    passed = 0
    with (output / 'corners.tsv').open('w') as out:
        print('band', 'box', 'min_estimated_slack_over_t2_2^-128', sep='\t', file=out)
        for i, boxes in groups.items():
            count = 0
            for _, j, l, r, c, d, top, err in boxes:
                a, b = l << 97, r << 97
                margin = min(slack(t, u, top-err) for t in (a,b) for u in (c,d))
                margin -= 2*cost(i, a, b, c, d)
                print(i, j, margin, sep='\t', file=out)
                count += int(margin >= 0)
            if count == len(boxes):
                complete.append(i)
            passed += count
    print('corner candidates', passed, 'bands', complete)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--output", type=Path, default=Path("build/stage7c5/generated"))
    parser.add_argument("--bands", type=int, nargs="+", default=[20, 22, 27, 28, 31, 34])
    parser.add_argument("--screen-corners", action="store_true",
                        help="rank all remaining cells by estimated corner slack instead of emitting Lean")
    args = parser.parse_args()
    initialize(args.certificate, args.output)
    if args.screen_corners:
        screen_corners(args.output)
    else:
        for band in args.bands:
            shards(band, args.output)
