"""Screen the sign and original negative target on the Stage 7C-8 remainder.

These are numerical diagnostics, independent of the Lean sign proofs.
The interval estimate uses the signed 256-bit frames and exact minima
of the two piecewise linear profiles. The interpolation estimate resamples
the archived G96 interpolant, so its hits are candidates, not certificates.
The componentwise grid search keeps the existing analytic majorant.
Bit-width replay rounds an already constructed frame and the 256-bit
exponential lookup outwards to the selected radial precision.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import cache
import json
from math import comb
from multiprocessing import get_context
from pathlib import Path

from flint import arb, arb_mat, ctx, fmpq

import phase_check as phase
import phase_cost as cost
from phase_sweep import configure, outward, round_row

WIDTHS = (64, 80, 96, 112, 128, 160, 192)
CUTOFFS = (40, 48, 64, 80, 128, 256)
SIZES = (3, 4, 5, 6, 7, 9, 11, 13, 15, 17)
GRIDS = sorted((i*j, i, j) for i in SIZES for j in SIZES)
STRIPS = sorted((i*j, i, j) for i in (1, 2, 4, 8, 16) for j in (1, 2, 4, 8) if i*j <= 32)
point_cos = phase.cosine


def cosine(box):
    """Avoid repeated interval doubling across an entire phase arc."""
    a, b = box
    m = (a+b)//2
    r = b-m
    lo, hi = point_cos((m, m))
    sine = point_cos(phase.sub(phase.down(phase.PI, 2), (m, m)))
    delta = ((2*r*max(map(abs, sine)) + r*r) >> (phase.B+1)) + 1
    return max(-phase.Q, lo-delta), min(phase.Q, hi+delta)


@cache
def price(u):
    i = bisect_right(phase.knots, u)-1
    if i >= len(phase.knots)-1:
        return F(0)
    x, y = phase.knots[i:i+2]
    p, q = phase.levels[i:i+2]
    return p+(u-x)*(q-p)/(y-x)


@cache
def floor_price(a, b):
    left, right = [bisect_right(phase.knots, t) for t in (a, b)]
    return min([price(a), price(b)]+phase.levels[left:right])


def rounded_decay(a, b):
    shift = 256-phase.B
    return outward(phase.exp_at(a << shift, b << shift, 256), shift)


def direct(frame, c, d, cutoff):
    a, b = (F(t, phase.Q) for t in frame[0])
    fee = floor_price(c, d)+a**6*floor_price(a*c, b*d)
    u = phase.rat(c)[0], phase.rat(d)[1]
    return phase.value(frame, u, cutoff=cutoff, decay=rounded_decay)[1]-phase.rat(fee)[0]


def ball(v):
    return arb(fmpq(v.numerator, v.denominator))


@cache
def nodes(n):
    return [(1+arb.cos_pi_fmpq(fmpq(i, n-1)))/2 for i in range(n)]


@cache
def basis(n, m):
    return arb_mat([[comb(m-1, k)*x**k*(1-x)**(m-k-1) for k in range(m)]
                    for x in nodes(n)])


@cache
def transform(n, temporal):
    # Elevation to degree seven allows exact subtraction of the scaled
    # profile line after interpolation of the smooth part alone.
    if n == 17:
        return basis(17, 17).inv()
    m = max(8, n) if temporal else n
    elevate = arb_mat([[fmpq(comb(n-1, j)*comb(m-n, k-j), comb(m-1, k))
                         if 0 <= k-j <= m-n else 0 for j in range(n)] for k in range(m)])
    return elevate * basis(n, n).inv() * basis(n, 17) * transform(17, False)


def powers(a, b, n, k):
    return [ball(sum(F(comb(j, l)*comb(k, l), comb(n-1, l))*a**(k-l)*(b-a)**l
                     for l in range(min(j, k)+1))) for j in range(n)]


@cache
def sample(n):
    return basis(n, 17)*transform(17, False)


def endpoints(x):
    return int(x.lower().floor().unique_fmpz()), int(x.upper().ceil().unique_fmpz())


def arguments(a, b, n):
    return [endpoints((ball(a)+ball(b-a)*x)*2**256) for x in nodes(n)]


def replay(w, values, a, b, c, d, nt, nu, allowance, frame):
    """Re-evaluate the actual nodes of the selected interpolant.

    At a Lobatto node the degree elevation and the scaled price correction
    leave the residual value unchanged. Compare each rounded enclosure to
    that value before applying the uniform amplification factor.
    """
    prices = tuple(F(w[k]) for k in ('sd', 'yd', 'ss', 'ys'))
    phase.floor_line(c, d, *prices[:2])
    phase.floor_line(a*c, b*d, *prices[2:])
    samples = sample(nt)*values*sample(nu).transpose()
    net = [endpoints(x*2**192) for x in samples.entries()]
    args = arguments(c, d, nu)
    for bits in WIDTHS:
        radius = int((allowance*(1 << bits)/34).lower().floor().unique_fmpz())
        if radius <= 0:
            continue
        rows = [frame(nt, j, bits) for j in range(nt)]
        configure(bits)
        try:
            sd, yd, ss, ys = map(phase.rat, prices)
            points = [outward(x, 256-bits) for x in args]
            test = []
            for j, row in enumerate(rows):
                t = row[0]
                t6 = phase.powers(t, 6)[-1]
                m = phase.add(sd, phase.mul(phase.mul(t, t6), ss))
                z = phase.add(yd, phase.mul(t6, ys))
                for k, x in enumerate(points):
                    y = phase.add(phase.add(z, phase.mul(m, x)), outward(net[j*nu+k], 192-bits))
                    test.append((row, x, y))
            for cut in CUTOFFS:
                for row, x, y in test:
                    lo, hi = phase.value(row, x, cutoff=cut, decay=rounded_decay)
                    if hi-y[0] > radius or y[1]-lo > radius:
                        break
                else:
                    return bits, cut
        finally:
            configure(256)
    return 0, 0


def candidate(g, w, a, b, c, d, m, target, frame):
    radius = max(F(7, 4000), c/2)
    bound = (m[0] + m[1]*(d+radius))/cost.Q
    t_cost = {i: 4*bound*((b-a)/(2*a))**i for i in SIZES}
    u_cost = {i: 24*bound*((d-c)/(4*radius))**i for i in SIZES}
    slack = target-F(max(g[k] for k in (0, 16, 272, 288)), 2**96)
    values = arb_mat([g[k:k+17] for k in range(0, 289, 17)])/2**96

    def gap(nt, nu):
        net = transform(nt, True)*values*transform(nu, False).transpose()
        if nt < 8:
            # G96 represents F - hat. Add interpolated hat and subtract
            # exact hat. Its direct affine part commutes with interpolation.
            ss, ys = (ball(F(w[key])) for key in ('ss', 'ys'))
            ts = [ball(a)+ball(b-a)*x for x in nodes(17)]
            op = transform(nt, True)
            delta = []
            for k in (6, 7):
                v = op*arb_mat([[t**k] for t in ts])
                delta.append([v[i, 0]-z for i, z in enumerate(powers(a, b, 8, k))])
            for i in range(8):
                for j in range(nu):
                    net[i, j] += ys*delta[0][i] + ss*delta[1][i]*ball(c+(d-c)*j/(nu-1))
        return min((ball(target)-v).lower() for v in net.entries())

    best = limited = (0, 0)
    for _, nt, nu in GRIDS:
        if best[0] and max(nt, nu) > 11:
            continue
        tol = t_cost[nt]+u_cost[nu]+F(34, 2**96)
        if tol > slack or not ball(tol) <= gap(nt, nu):
            continue
        if not best[0]:
            best = nt, nu
        if max(nt, nu) <= 11:
            limited = nt, nu
            break
    precision = 0, 0
    if frame and best[0]:
        nt, nu = best
        allowance = gap(nt, nu)-ball(t_cost[nt]+u_cost[nu])
        precision = replay(w, values, a, b, c, d, nt, nu, allowance, frame)
    return (*best, *limited), precision


def band(job):
    i, replay_grid = job
    phase.cosine = cosine
    data = json.loads((phase.archive/phase.names[i]).read_text())
    if data['band'] != phase.data['s']['bands'][i]:
        raise ValueError(f'band {i} mismatch')
    a, b = (F(data['band'][k]) for k in ('tlo', 'thi'))
    m = phase.constants.envelope(b)

    @cache
    def frame(k, j):
        return phase.radial((phase.rat(a+(b-a)*j/k)[0], phase.rat(a+(b-a)*(j+1)/k)[1]))

    @cache
    def rounded(kt, t, bits):
        return round_row(frame(kt, t), 256-bits)

    @cache
    def point(nt, j):
        return phase.radial(arguments(a, b, nt)[j])

    @cache
    def rounded_point(nt, j, bits):
        return round_row(point(nt, j), 256-bits)

    results = []
    for _, j, l, r, x, y, top, rem in phase.cells[i]:
        c, d = F(x, 2**17), F(y, 2**17)
        w = data['witnesses'][j]
        g = list(map(int, w['G96']))
        row, col = divmod(g.index(max(g)), 17)
        old = F(rem-top, 2**100)
        z = data['band']['boxes'][j]
        if ((l, r) != (a*2**31, b*2**31) or (c, d) != (F(z['uc']), F(z['ud']))
                or old != F(z['poly'][0]['c'])+F(z['rem'])):
            raise ValueError(f'cell {i}/{j} mismatch')

        def check(kt, ku, target, bits=256, cutoff=256):
            # Start on the side of the largest archived nodal value.
            for t in sorted(range(kt), key=lambda q: abs((16-row)*kt-16*q-8)):
                # Make every new frame at full precision before switching
                # the phase_check arithmetic in this worker.
                fr = frame(kt, t) if bits == 256 else rounded(kt, t, bits)
                for u in sorted(range(ku), key=lambda q: abs((16-col)*ku-16*q-8)):
                    if bits != 256:
                        configure(bits)
                    try:
                        upper = direct(fr, c+(d-c)*u/ku, c+(d-c)*(u+1)/ku, cutoff)
                    finally:
                        if bits != 256:
                            configure(256)
                    if upper > target:
                        return False
            return True

        for label, goal in [('sign', F(0)), ('original', old)]:
            target = phase.rat(goal)[0]
            box = next(((kt, ku) for _, kt, ku in STRIPS if check(kt, ku, target)), (0, 0))
            precision = (0, 0)
            if box[0]:
                precision = next(((bits, cut) for bits in WIDTHS
                                  for cut in CUTOFFS
                                  if check(*box, target >> (256-bits), bits, cut)), (0, 0))
            evaluate = rounded_point if replay_grid and label == 'sign' else None
            sizes, node_width = candidate(g, w, a, b, c, d, m, goal, evaluate)
            results.append((i, j, label, *box, *sizes, *precision, *node_width, -16*max(g)+rem-top, rem))
    return results


def main():
    global WIDTHS, CUTOFFS
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--output', type=Path, default=Path('build/sign'))
    parser.add_argument('-j', type=int, choices=range(1, 25), default=6)
    parser.add_argument('--replay-grid', action='store_true',
                        help='re-evaluate all nodes of the selected sign grids')
    parser.add_argument('--fixed', nargs=2, type=int, metavar=('BITS', 'CUTOFF'),
                        help='replay at one radial precision and Gaussian cutoff')
    args = parser.parse_args()
    if args.fixed:
        bits, cutoff = args.fixed
        if bits not in WIDTHS or cutoff not in CUTOFFS:
            parser.error(f'choose BITS in {WIDTHS} and CUTOFF in {CUTOFFS}')
        WIDTHS, CUTOFFS = (bits,), (cutoff,)
    phase.init(args.archive, args.output)
    ctx.prec = 320
    with get_context('fork').Pool(args.j) as pool:
        jobs = [(i, args.replay_grid) for i in sorted(phase.cells)]
        rows = [r for part in pool.imap(band, jobs) for r in part]
    with (args.output/'sign_sweep.tsv').open('w') as out:
        print('band', 'leaf', 'goal', 'kt', 'ku', 'nt', 'nu', 'nt11', 'nu11',
              'bits', 'cutoff', 'node_bits', 'node_cutoff', 'original_slack100', 'rem100', sep='\t', file=out)
        for row in rows:
            print(*row, sep='\t', file=out)
    for label in ('sign', 'original'):
        subset = [r for r in rows if r[2] == label]
        print(label, 'leaves', len(subset), 'slack=rem+2^-96',
              sum(r[-2] == r[-1]+16 for r in subset))
        print('boxes', Counter(r[3]*r[4] for r in subset))
        print('radial_precision', Counter(r[9:11] for r in subset if r[3]))
        if args.replay_grid and label == 'sign':
            print('node_precision', Counter(r[11:13] for r in subset))
        print('grid', Counter(r[5:7] for r in subset))
        print('both_axes_at_most_11', sum(r[7] > 0 for r in subset))
        print('boxes_or_both_axes_at_most_11', sum(bool(r[3] or r[7]) for r in subset))
        print('nodes', sum(r[5]*r[6] for r in subset))


if __name__ == '__main__':
    main()
