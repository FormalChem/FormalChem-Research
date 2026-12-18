"""Survey a single log-time polynomial and radial secant per original leaf.

Round each radial basis endpoint and slope outwards to the indicated
fractional precision. The time table has 96 fractional bits and the
interval operations use 128, as in the witness generator. No subdivision
is allowed here. These are numerical search hits, never Lean premises.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path

from adaptive_search import Q, ONE, add, mul, sub, point, g, f, s, setup, rates, charge, TAIL
from general_inventory import inventory
from adaptive_diagnostic import BITS, DEGREES


def quantize(basis, bits):
    scale = 1 << (128-bits)
    return [tuple((a//scale*scale, -(-b//scale)*scale) for a, b in row) for row in basis]


def hits(row, n):
    i, _, A, B, c, d, top, err = row
    a, b = A << 97, B << 97
    if c < TAIL < d:
        return set()
    m, radius, _ = f.table(i, n)
    if 2*89*radius > (n+1)*Q:
        return set()
    h, _ = g.price(a, b, c, d)
    # Above the local expansion regime, only the full-domain upper bound applies.
    fee = (charge(i, n, a, b, c, d, h, g.rate(b)) if b*5000 > Q else
           min(charge(i, n, a, b, c, d, h, v[0]) for v in rates(i, a, b, c, d)))
    q = (top-err) << 28
    if c >= TAIL:
        time = a, b
        bias = mul(time, sub(ONE, mul(mul(point(s.alpha), add(ONE, time)), point(c << 111))))
        value = mul(mul(time, time), add(bias, point(2*fee)))[1]
        return set(BITS) if value <= -q else set()
    pivots = g.centers(c, d)
    rows = g.shift_table(i, n, pivots)
    passed = set()
    for side in (False, True):
        raw = g.shifted(c, d, side, pivots)
        for bits in BITS:
            if bits in passed:
                continue
            basis = quantize(raw, bits)
            z = f.linefloor(a, b, c, d, side, m, rows, basis)
            if z > 0:
                base = f.contracted(rows, basis, 0)
                upper, _ = f.time_bound(m, a, b, base, d if side else c, fee)
                if upper + q <= z << 8:
                    passed.add(bits)
    return passed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--output', type=Path, default=Path('build/stage7c8'))
    args = parser.parse_args()
    setup(args.certificate, args.output)
    inventory(args.output)
    cells = defaultdict(list)
    for line in (args.output/'remaining_7c7.tsv').read_text().splitlines()[1:]:
        row = tuple(map(int, line.split()))
        cells[row[0]].append(row)
    with (args.output/'tiers.tsv').open('w') as out:
        print('degree', 'bits', 'leaves', 'bands', sep='\t', file=out)
        for degree in DEGREES:
            totals, bands = Counter(), Counter()
            for rows in cells.values():
                counts = Counter(bit for row in rows for bit in hits(row, degree+1))
                totals.update(counts)
                bands.update(bit for bit in BITS if counts[bit] == len(rows))
            for bits in BITS:
                print(degree, bits, totals[bits], bands[bits], sep='\t', file=out)
            out.flush()


if __name__ == '__main__':
    main()
