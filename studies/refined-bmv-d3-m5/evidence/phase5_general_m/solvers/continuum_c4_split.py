#!/usr/bin/env python3
"""WP-5A2 route B: the opposite-vertex hyperbolic split and the unbounded-rank
Schur-multiplier kernels for the continuum inequality (C_4).

Three bounded computations, none of them touching a solver of the proving
pipeline:

1. ``split_identity``  -- the identity
      6[h0,h1,h2,h3]exp
        = 6 int_0^1 s(1-s) e^{s(h0+h2)/2+(1-s)(h1+h3)/2}
              * sinh(s(h0-h2)/2)/(s(h0-h2)/2)
              * sinh((1-s)(h1-h3)/2)/((1-s)(h1-h3)/2) ds
   is verified **exactly** in the Q-span of the exponentials ``e^q``, q rational
   (Lindemann-Weierstrass: distinct rational exponents are Q-linearly
   independent).  The right hand side is integrated in closed form,
   ``int_a^b e^{(B+d)s} ds = (e^{b(B+d)} - e^{a(B+d)})/(B+d)``, which the code
   evaluates on the interval ``[0, 1]`` as ``(e^{B+d}-1)/(B+d)``, so no
   quadrature enters the check.

2. ``reciprocal_obstruction`` -- exact rational re-derivation of the two known
   NO-GO signals for reciprocal denominators: the opposite-vertex sextic
   kernel ``1/((p1+q2)(p2+q1))`` gives the 2x2 matrix [[1/9,1/8],[1/8,1/9]]
   with lambda_min = -1/72, and the hyperbolic reciprocal factor ``sinh(d)/d``
   sampled at the separation d = 2 gives [[1,S],[S,1]] with S = sinh(2)/2 > 5/3,
   hence lambda_min = 1 - sinh(2)/2 < 1 - (10/3)/2 = -2/3.

3. ``multiplier_scan`` -- numerical (not a proof) least eigenvalue of the
   hyperbolic Schur multiplier on endpoint node sets with k = 5, 6, 8, 12 and
   log-spectral spans of 4, 16, 256 and 65536 (the largest span scanned),
   contrasted with the positive Cauchy/Laplace kernel ``2/(u_p+u_q)``.

Usage:  python3 -B solvers/continuum_c4_split.py
"""
import json
import os
import sys
from fractions import Fraction as Fr
from itertools import product
from pathlib import Path

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
import mpmath as mp                                              # noqa: E402

HERE = Path(__file__).resolve().parent


# --------------------------------------------------------------------------
# 1. exact split identity in Q(e^Q)
# --------------------------------------------------------------------------

def divided_difference(h):
    """[h0,h1,h2,h3]exp as a rational combination of exponentials e^h_k."""
    out = {}
    for k, x in enumerate(h):
        scale = Fr(1)
        for l, y in enumerate(h):
            if l != k:
                scale *= (x - y)
        out[Fr(x)] = out.get(Fr(x), Fr(0)) + Fr(1) / scale
    return out


def split_integral(h):
    """6 * int_0^1 ... ds  as a rational combination of exponentials e^q."""
    h = [Fr(x) for x in h]
    a = (h[0] - h[2]) / 2
    b = (h[1] - h[3]) / 2
    constant = (h[1] + h[3]) / 2
    slope = ((h[0] + h[2]) - (h[1] + h[3])) / 2
    if a == 0 or b == 0:
        raise ValueError('degenerate split: distinct opposite nodes required')
    out = {}
    # sinh(a s) sinh(b(1-s)) = (1/4) sum sigma e^{c + d s}
    modes = [(Fr(1), b, a - b), (Fr(-1), -b, a + b),
             (Fr(-1), b, -a - b), (Fr(1), -b, b - a)]
    factor = Fr(6, 1) / (4 * a * b)
    for sigma, c, d in modes:
        denominator = slope + d
        if denominator == 0:
            raise ValueError('degenerate quadrature slope')
        # int_0^1 e^{(slope+d)s} ds = (e^{slope+d} - 1)/(slope+d)
        high = constant + c + slope + d
        low = constant + c
        out[high] = out.get(high, Fr(0)) + factor * sigma / denominator
        out[low] = out.get(low, Fr(0)) - factor * sigma / denominator
    return {key: value for key, value in out.items() if value}


def split_identity():
    cases = [(0, 1, 2, 3), (0, 1, 3, 7), (0, 2, 5, 11), (0, 3, 4, 10),
             (1, 2, 8, 13), (0, 5, 6, 17), (2, 3, 7, 12), (0, 1, 9, 20)]
    results = []
    for h in cases:
        left = {key: 6 * value for key, value in divided_difference(h).items()}
        right = split_integral(h)
        keys = set(left) | set(right)
        difference = {k: left.get(k, Fr(0)) - right.get(k, Fr(0)) for k in keys}
        difference = {k: v for k, v in difference.items() if v}
        if difference:
            raise SystemExit('split identity fails for %r: %r' % (h, difference))
        results.append({'h': list(h), 'exponentials': len(keys),
                        'coefficient_residual': 0})
    return {'cases': len(results), 'result': results,
            'statement': 'exact in the Q-span of {e^q : q in Q}, '
                         'distinct rational exponents Q-linearly independent'}


# --------------------------------------------------------------------------
# 2. exact reciprocal-kernel obstructions
# --------------------------------------------------------------------------

def reciprocal_obstruction():
    """Exact reciprocal-kernel signals (the established permanent NO-GO pair)."""
    paths = [(1, 2), (2, 1)]
    kernel = [[Fr(1, (p[0] + q[1]) * (p[1] + q[0])) for q in paths] for p in paths]
    lambda_min = kernel[0][0] - kernel[0][1]
    return {'opposite_vertex_sextic': {
                'paths': [list(p) for p in paths],
                'matrix': [[str(x) for x in row] for row in kernel],
                'lambda_min': str(lambda_min),
                'negative': lambda_min < 0},
            'hyperbolic_reciprocal': {
                'function': 'sinh(d)/d, inverse of the Kosaki kernel d/sinh(d)',
                'matrix': [['1', 'sinh(2)/2'], ['sinh(2)/2', '1']],
                'sinh_2_lower_bound': str(Fr(10, 3)),
                'lambda_min_upper_bound': str(1 - Fr(10, 3) / 2),
                'lambda_min_exact_value_decimal': '-0.8134302...',
                'negative': 1 - Fr(10, 3) / 2 < 0,
                'note': 'sinh 2 = sum 2^(2k+1)/(2k+1)! > 2 + 4/3 = 10/3, hence '
                        'sinh(2)/2 > 5/3 and the minimum eigenvalue of the 2x2 '
                        'principal submatrix [[1, sinh(2)/2], [sinh(2)/2, 1]] '
                        'is 1 - sinh(2)/2, strictly below 1 - (10/3)/2 = -2/3; '
                        'the exact value is 1 - sinh(2)/2 = -0.8134302...',
                'obstruction': 'the multiplier sinh(c*Delta)/(c*Delta) therefore '
                               'cannot be used as a positive semidefinite Schur '
                               'multiplier on any two-point node set of the '
                               'opposite-vertex kernel'}}


def kernel_matrix(u, c, kind):
    if kind == 'kosaki':
        f = lambda d: mp.mpf(1) if d == 0 else d / mp.sinh(d)
        return [[f(c * (x - y)) for y in u] for x in u]
    if kind == 'reciprocal':
        f = lambda d: mp.mpf(1) if d == 0 else mp.sinh(d) / d
        return [[f(c * (x - y)) for y in u] for x in u]
    return [[2 / (x + y) for y in u] for x in u]


def least_eigenvalue(matrix):
    a = mp.matrix(matrix)
    return min(mp.eigsy(a, eigvals_only=True))


def multiplier_scan():
    """Numerical tier only: least eigenvalue of the candidate kernels."""
    mp.mp.dps = 40
    rows = []
    for k in (5, 6, 8, 12):
        for span in (4, 16, 256, 65536):
            half = mp.log(span) / 2
            u = [mp.e ** (-half + 2 * half * mp.mpf(j) / (k - 1)) for j in range(k)]
            for c in (mp.mpf('0.5'), mp.mpf(1)):
                rows.append({
                    'nodes': k, 'span': span, 'c': float(c),
                    'kosaki_min_eig': float(least_eigenvalue(kernel_matrix(u, c, 'kosaki'))),
                    'reciprocal_min_eig': float(least_eigenvalue(kernel_matrix(u, c, 'reciprocal'))),
                    'laplace_min_eig': float(least_eigenvalue(kernel_matrix(u, c, 'laplace')))})
    return {'rows': rows,
            'positive_kosaki': sum(1 for r in rows if r['kosaki_min_eig'] > 0),
            'positive_laplace': sum(1 for r in rows if r['laplace_min_eig'] > 0),
            'negative_reciprocal': sum(1 for r in rows if r['reciprocal_min_eig'] < 0),
            'samples': len(rows)}


USAGE = ('usage: continuum_c4_split.py\n\n'
         'Recompute the split identity, the reciprocal obstructions and the\n'
         'multiplier scan, then rewrite continuum_c4_results.json.  It takes\n'
         'no input; -h prints this line instead of running the scan.\n')


def main(argv=()):
    if argv:
        sys.stdout.write(USAGE if argv[0] in ('-h', '--help') else '')
        return 0 if argv[0] in ('-h', '--help') else 2
    payload = {'split_identity': split_identity(),
               'reciprocal_obstruction': reciprocal_obstruction(),
               'multiplier_scan': multiplier_scan(),
               'scope': 'phase5_general_m / WP-5A2 route B (continuum (C_4)); '
                        'the split identity and the reciprocal obstructions are '
                        'exact, multiplier_scan is numerical only',
               'lean': 'not_run',
               'external_audit': 'not_run'}
    (HERE / 'continuum_c4_results.json').write_text(
        json.dumps(payload, indent=2, sort_keys=True) + '\n')
    print(json.dumps({key: (value if key != 'split_identity' else
                            {'cases': value['cases']})
                      for key, value in payload.items()}, indent=2,
                     default=str, sort_keys=True))
    for row in payload['multiplier_scan']['rows'][:6]:
        print(row)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
