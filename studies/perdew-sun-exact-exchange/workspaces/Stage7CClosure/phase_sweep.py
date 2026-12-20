"""Screen rectangular Lobatto error budgets and replay rounded 7C-9 frames.

The grid screen keeps the 7C-9 majorant, top, and factors 4, 24, and 34.
A budget fit is necessary under that model. Only the 17 by 17 grid has
the corresponding interpolation proof. The bit search rounds the 256-bit
frame and arguments outwards before evaluating the radial sums.
"""
import argparse
import json
from collections import Counter
from fractions import Fraction as F
from multiprocessing import get_context
from pathlib import Path
from time import monotonic

import phase_check as phase
import phase_cost as cost

WIDTHS = (96, 112, 128, 160, 192, 224, 256)
SIZES = range(5, 18, 2)


def outward(v, shift):
    return v[0] >> shift, -(-v[1] >> shift)


def round_row(row, shift):
    t, tt, gs, rates, coeff, near = row

    def convert(interval):
        return outward(interval, shift)

    return (convert(t), convert(tt),
            [(convert(r), list(map(convert, poly))) for r, poly in gs],
            list(map(convert, rates)), list(map(convert, coeff)),
            [(i, j, convert(w)) for i, j, w in near])


def budget(a, b, c, d, env, rem):
    base, slope = env
    r, u = cost.rat(F(7, 4000)), cost.rat(c/2)
    ru = cost.down(cost.add(cost.add(r, u), cost.add(cost.difference(r, u),
                                                    cost.difference(u, r))), 2)
    m = F(base + cost.mul((0, slope), cost.add(cost.rat(d), ru))[1], cost.Q)
    x, y = (b-a)/(2*a), (d-c)/(4*max(F(7, 4000), c/2))
    t_cost = {i: 4*m*x**i for i in SIZES}
    u_cost = {j: 24*m*y**j for j in SIZES}
    margin = F(rem, 2**100) - t_cost[17] - u_cost[17]
    noise = F(34, 2**96)
    assert margin >= noise
    _, nt, nu = min((i*j, i, j) for i in SIZES for j in SIZES
                    if t_cost[i] + u_cost[j] + noise <= F(rem, 2**100))
    return nt, nu, margin


def configure(bits):
    phase.B = bits
    phase.Q = 1 << bits
    phase.O = phase.Q, phase.Q
    phase.alpha = phase.rat(phase.data['s']['alpha'])


def fits(rows, arguments, net, prices):
    shift = 256 - phase.B
    sd, yd, ss, ys = map(phase.rat, prices)
    for i, row in enumerate(rows):
        t = row[0]
        t6 = phase.powers(t, 6)[-1]
        slope = phase.add(sd, phase.mul(phase.mul(t, t6), ss))
        bias = phase.add(yd, phase.mul(t6, ys))
        for j, v in enumerate(arguments):
            u = outward(v, shift)
            y = phase.sub(phase.value(row, u), phase.add(bias, phase.mul(slope, u)))
            z = phase.add(y, outward(net[17*i+j], shift))
            if max(-z[0], z[1]) > phase.Q >> 96:
                return False
    return True


def sweep(i):
    configure(256)
    file = json.loads((phase.archive / phase.names[i]).read_text())
    assert file['band'] == phase.data['s']['bands'][i]
    a, b = map(F, (file['band']['tlo'], file['band']['thi']))
    rows = [phase.radial(x) for x in phase.nodes(a, b)]
    env = phase.constants.envelope(b)
    leaves, costs = {}, {}
    for _, j, lo, hi, left, right, top, rem in phase.cells[i]:
        c, d = F(left, 2**17), F(right, 2**17)
        assert (a*2**31, b*2**31) == (lo, hi)
        box = file['band']['boxes'][j]
        assert (F(box['uc']), F(box['ud']), F(box['rem'])*2**100) == (c, d, rem)
        w = file['witnesses'][j]
        prices = tuple(F(w[k]) for k in ('sd', 'yd', 'ss', 'ys'))
        leaves[j] = phase.nodes(c, d), phase.grid(w, top), prices
        costs[j] = budget(a, b, c, d, env, rem)
    passed = {}
    for bits in WIDTHS:
        configure(bits)
        rounded = [round_row(row, 256-bits) for row in rows]
        for j, args in leaves.items():
            if j not in passed and fits(rounded, *args):
                passed[j] = bits
        if len(passed) == len(leaves):
            break
    return [(i, j, passed.get(j, 0), *costs[j]) for j in leaves]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--output', type=Path, default=Path('build/phase'))
    parser.add_argument('-j', type=int, choices=range(1, 25), default=24)
    parser.add_argument('--bands', type=int, nargs='+')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('enable Python assertions')
    start = monotonic()
    phase.init(args.archive, args.output)
    order = args.bands or sorted(phase.cells, key=lambda i: -len(phase.cells[i]))
    with get_context('fork').Pool(args.j) as pool:
        rows = sorted(row for band in pool.imap_unordered(sweep, order) for row in band)
    with (args.output / 'phase_sweep.tsv').open('w') as out:
        print('band', 'leaf', 'bits', 'nt_budget', 'nu_budget', 'noise_budget', sep='\t', file=out)
        for row in rows:
            print(*row, sep='\t', file=out)
    print('bands', len(order), 'leaves', len(rows), 'bits', Counter(row[2] for row in rows))
    print('grid_budget', Counter(row[3:5] for row in rows))
    for exponent in (56, 64, 80, 95, 96):
        print('eps_exponent', exponent, 'fits', sum(r[-1] >= F(34, 2**exponent) for r in rows))
    print('seconds', round(monotonic()-start, 2))
    if any(row[2] == 0 for row in rows):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
