"""Refresh the finite coefficient tables between the marked lines of each Lean file."""
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / 'theory'))
import certify_m3
import certify_m4


def gap_table():
    _, q = certify_m3.construct(5)
    _, order, _, chart = certify_m3._polynomials['corner_charts'](q)
    degree = max(map(sum, q))
    rows = [[0] * (degree - i + 1) for i in range(degree + 1)]
    for i in range(degree - order + 1):
        d = order + i
        mid = [sum(comb(degree-order-k, i-k) * chart.get((k, l), 0)
                   for k in range(i+1)) for l in range(d+1)]
        rows[degree-d] = [sum(comb(d-l, j-l)*mid[l] for l in range(j+1))
                          for j in range(d+1)]
    assert sum(c > 0 for row in rows for c in row) == 1552
    return rows


def bernstein_table(p):
    poly, edges = certify_m4.construct(p)
    assert edges == (2, 2)
    dx, dy = (max(e[k] for e in poly) for k in (0, 1))
    return [[sum(c * comb(dx-k, i-k) * comb(dy-l, j-l)
                 for (k, l), c in poly.items() if k <= i and l <= j)
             for j in range(dy+1)] for i in range(dx+1)]


def render(name, rows):
    assert min(map(min, rows)) >= 0
    data = ',\n   '.join('[' + ', '.join(map(str, r)) + ']' for r in rows)
    visibility = '' if name == 'gapCoeffs' else 'private '
    return f'{visibility}def {name} : List (List ℕ) :=\n  [{data}]\n'


def replace(file, content):
    path = ROOT / file
    a, tail = path.read_text().split('-- BEGIN COEFFICIENTS\n')
    _, b = tail.split('-- END COEFFICIENTS\n')
    path.write_text(a + '-- BEGIN COEFFICIENTS\n' + content + '-- END COEFFICIENTS\n' + b)


if __name__ == '__main__':
    replace('Cert53.lean', render('gapCoeffs', gap_table()))
    replace('Cert44.lean', '\n'.join(render(f'bernstein{p}', bernstein_table(p)) for p in range(3)))
