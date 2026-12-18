"""Degree-16 signed Chebyshev diagnostic on the 7C-6 inventory.

Use the Stage 7B2 Python environment and the archive containing panel.py,
unpol7_stage7.json and unpol7_cert.json. No numerical result is imported
by Lean. Each radial function is evaluated after summing its signed
frequency coefficients. Both profile lines use all clipped knots.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from multiprocessing import get_context
from pathlib import Path
import sys
from time import monotonic

from full_inventory import export


def analyze(i):
    from panel import Band, ar, arb_mat, BT, BTr, line, nodevals
    a, b = (F(record[i][k]) for k in ('tlo', 'thi'))
    band = Band(budget, kernel, a, b)
    for j, _, _, _, _, top, err in cells[i]:
        leaf = record[i]['boxes'][j]
        c, d = map(F, (leaf['uc'], leaf['ud']))
        sd, yd = line(budget.profile, c, d)
        ss, ys = line(budget.profile, a*c, b*d)
        # Round the whole signed function once at each tensor node.
        # 17/32 instead of the original unit error gives strict headroom.
        nodes = nodevals(c, d)
        grid = []
        for r in band.rr:
            slope = ar(sd) + ar(ss)*r.t**7
            base = ar(yd) + ar(ys)*r.t**6
            row = []
            for x in nodes:
                y = (r.value(x) - base - slope*x)*2**96
                q = int((y.mid()+ar(F(1, 2))).floor().unique_fmpz())
                if not abs(y-q) < ar(F(17, 32)):
                    raise ArithmeticError((i, j, x))
                row.append(q)
            grid.append(row)
        upper = max(v.upper() for v in (BT*arb_mat(grid)*BTr).entries())/2**96
        bound = upper + band.remainder(c, d) + ar(F(34*17, 32*2**96))
        gap = ar(F(err-top, 2**100))-bound
        yield i, j, int(gap > 0), float(gap.lower()), float(-bound.upper())


def run(i):
    return list(analyze(i))


def main():
    global budget, kernel, cells, record
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--output', type=Path, default=Path('build/stage7c7'))
    parser.add_argument('-j', type=int, choices=range(1, 21), default=2)
    args = parser.parse_args()
    sys.path.insert(0, str(args.archive.resolve()))
    from panel import Budget, Kernel, strict
    from replay import data_cs
    start = monotonic()
    export(args.output)
    cert = strict(args.archive/'unpol7_cert.json')
    data = strict(args.archive/'unpol7_stage7.json')
    if (data_cs(cert) != data['cs'] or cert['alpha'] != data['s']['alpha']
            or cert['knots'] != data['h']['knots'] or cert['h'] != data['h']['values']):
        raise ValueError("inconsistent certificate")
    record = data['s']['bands']
    budget, kernel = Budget(cert), Kernel(cert)
    cells = defaultdict(list)
    for line in (args.output/'remaining_7c6.tsv').read_text().splitlines()[1:]:
        i, j, *v = map(int, line.split())
        leaf = record[i]['boxes'][j]
        coords = [F(leaf[k])*2**b for k, b in zip(('ta','tb','uc','ud'), (31,31,17,17))]
        poly, = leaf['poly']
        if poly['dt'] or poly['du'] or coords+[-F(poly['c'])*2**100, F(leaf['rem'])*2**100] != v:
            raise ValueError((i, j))
        cells[i].append((j, *v))
    total = bands = 0
    order = [10, 23, 37, 45, 60, 65, 85, 100, 115, 125, 132]
    order += sorted(cells.keys()-set(order))
    with get_context('fork').Pool(args.j) as pool, (args.output/'chebyshev.tsv').open('w') as f:
        print('band', 'box', 'passed', 'slack', 'negative_margin', sep='\t', file=f)
        for rows in pool.imap(run, order):
            for row in rows:
                print(*row, sep='\t', file=f)
            f.flush()
            passed = sum(r[2] for r in rows)
            total += passed
            bands += int(passed == len(rows))
            print(rows[0][0], passed, len(rows), min(r[3] for r in rows),
                  min(r[4] for r in rows), round(monotonic()-start, 2), flush=True)
    print('passed', total, 'complete', bands, 'wall_s', round(monotonic()-start, 2))


if __name__ == '__main__':
    main()
