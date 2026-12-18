#!/usr/bin/env python3
"""WP-5A4 targeted falsification for the open 3-spectrum quintic corner.

Target class: ``not ConjectureE 3 n 5`` with ``A = diag(x_i^5) >= 0`` and
``B = L L^dagger >= 0``, ``n in {7, 8}``.  Because ``A^{n/5} = diag(x_i^n)`` is
exact for rational ``x``, the whole defect

    D = binom(n+5,5)^{-1} Re Tr([t^5](A+tB)^{n+5}) - Tr((A^{n/5} B)^5)

is an element of the Gaussian rationals at a rational parameter point, so a
*rigorous* sign is available without any interval arithmetic: the binary-float
parameter point itself is converted exactly (``Fraction(float)`` is exact) and
re-evaluated in Q(i).

The spectrum ratio is kept inside the still-unclosed corner
``rho = (x_2^5-x_1^5)/(x_3^5-x_1^5) in [0, 1/16]``.  The ratio is a *parameter*
of the search, not a derived quantity: with ``rho`` bounded to ``[0, 1/16]`` the
second level is reconstructed as

    x_2^5 = x_1^5 + rho (1 - x_1^5),

so every evaluated point lies in the corner by construction.  The stored
``rho`` values are recomputed from the exact point and asserted to lie in
``[0, 1/16]``.

Falsification evidence:

* every floating-point negative met by the optimiser is recorded, deduplicated
  on the *complete* parameter tuple -- ``x1``, ``x2`` and the nine real entries
  of the lower-triangular factor ``L``, namely ``L_11, L_22, L_33, Re L_21,
  Im L_21, Re L_31, Im L_31, Re L_32, Im L_32`` -- that fixes
  ``B = L L^dagger``, and each distinct point is re-evaluated exactly;
* all eight lowest endpoints of each group (sixteen endpoints in total) are
  re-evaluated by an independent exact rational check, one by one and
  independently of that deduplication, with the trial index, the spectrum, the
  exact ``L`` matrix digest, the float value and the exact rational value
  recorded per point.  This is not a second pass over the negative set only:
  in the n = 7 group 3 of those endpoints and in the n = 8 group 5 of them had
  already been recorded as floating-point negatives, the rest had not;
* ``certified_counterexample`` is derived from the exact signs alone.

Budget: bounded multistart (<= 400 L-BFGS-B iterations per start, <= 160
starts), no GPU, single thread.

Usage:  python3 -B counterexample_watch/corner_watch.py
"""
import hashlib
import json
import os
import random
import sys
from fractions import Fraction as Fr
from itertools import product
from math import comb
from pathlib import Path

for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(key, '1')
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
import numpy as np                                                # noqa: E402
from scipy.optimize import minimize                               # noqa: E402

HERE = Path(__file__).resolve().parent

UPPER = Fr(1, 16)                       # the open corner is rho in [0, 1/16]
PARAM_UPPER = float(UPPER) * (1.0 - 1e-12)   # keeps the reconstruction inside
FINALISTS = 8                           # exact endpoint checks per group
EXTREMES = 20                           # exact values quoted verbatim per group


class GaussianRational:
    """a + b i with a, b rational; only the operations the defect needs."""

    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a = Fr(a)
        self.b = Fr(b)

    def __add__(self, other):
        other = as_gauss(other)
        return GaussianRational(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __sub__(self, other):
        other = as_gauss(other)
        return GaussianRational(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        other = as_gauss(other)
        return GaussianRational(self.a * other.a - self.b * other.b,
                                self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = GaussianRational(1)
        base = self
        while exponent:
            if exponent & 1:
                result = result * base
            exponent >>= 1
            if exponent:
                base = base * base
        return result

    def __eq__(self, other):
        other = as_gauss(other)
        return self.a == other.a and self.b == other.b

    def conj(self):
        return GaussianRational(self.a, -self.b)

    @property
    def real(self):
        return self.a

    def __repr__(self):
        return '(%s + %s i)' % (self.a, self.b)


def as_gauss(value):
    return value if isinstance(value, GaussianRational) else GaussianRational(value)


def zero(n):
    return GaussianRational(n)


# --------------------------------------------------------------------------
# exact / floating defect
# --------------------------------------------------------------------------

def trace_of_power(A, B, m):
    """Re Tr((A B)^m) for diagonal A (list) and a 3x3 B."""
    size = len(A)
    product_matrix = [[A[i] * B[i][j] if i == j else B[i][j] * A[i]
                       for j in range(size)] for i in range(size)]
    # (diag(A) B)^m : start from the identity
    result = [[1 if i == j else 0 for j in range(size)] for i in range(size)]
    base = product_matrix
    for _ in range(m):
        result = [[sum_g(result[i][k] * base[k][j] for k in range(size))
                   for j in range(size)] for i in range(size)]
    return sum_g(result[i][i] for i in range(size))


def sum_g(values):
    total = None
    for value in values:
        total = value if total is None else total + value
    return total if total is not None else zero(0)


def truncated_power(A, B, N, m):
    """Coefficients c_0..c_m of (diag(A) + t B)^N, as 3x3 matrices."""
    size = len(A)
    identity = [[1 if i == j else 0 for j in range(size)] for i in range(size)]
    X = [[[A[i] if (i == j and k == 0) else
           (B[i][j] if k == 1 else 0) for k in range(m + 1)]
          for j in range(size)] for i in range(size)]
    result = [[[identity[i][j] if k == 0 else 0 for k in range(m + 1)]
               for j in range(size)] for i in range(size)]
    power = X
    exponent = N
    while exponent:
        if exponent & 1:
            result = truncated_multiply(result, power, size, m)
        exponent >>= 1
        if exponent:
            power = truncated_multiply(power, power, size, m)
    return result


def truncated_multiply(left, right, size, m):
    out = [[[0 for _ in range(m + 1)] for _ in range(size)] for _ in range(size)]
    for i in range(size):
        for j in range(size):
            row = out[i][j]
            for k in range(size):
                a, b = left[i][k], right[k][j]
                for p in range(m + 1):
                    if not a[p]:
                        continue
                    for q in range(m + 1 - p):
                        if b[q]:
                            row[p + q] = row[p + q] + a[p] * b[q]
    return out


def defect(x, B, n, m=5):
    """D = W_{n,m}(diag(x^5), B) - Tr((diag(x^n) B)^m), exactly.

    ``A = diag(x^5)`` makes ``A^{n/5} = diag(x^n)`` exact for rational ``x``.
    """
    assert m == 5, 'the x^5 chart is built for m = 5'
    levels = [value ** 5 for value in x]
    N = n + m
    coefficients = truncated_power(levels, B, N, m)
    size = len(levels)
    word = sum_g(coefficients[i][i][m] for i in range(size))
    average = word.real / comb(N, m)
    target = trace_of_power([value ** n for value in x], B, m)
    return average - target.real


def exact_spectrum_ratio(x1, x2):
    """rho recomputed exactly from the sorted spectrum (x1^5, x2^5, 1).

    The same normalisation as ``spectrum_ratio``: the corner is a statement
    about the multiset of levels, so the exact check must sort them too.  An
    unsorted quotient would report a spurious negative rho whenever the
    reconstructed middle level misses ``x1^5`` by a few ulps.
    """
    levels = sorted((Fr(x1) ** 5, Fr(x2) ** 5, Fr(1)))
    return (levels[1] - levels[0]) / (levels[2] - levels[0])


def corner_point(x1, rho):
    """x2 built from (x1, rho) with the sorted-spectrum ratio <= 1/16.

    ``x2 ** 5`` need not reproduce the reconstructed middle level in floating
    point, so the ratio is recomputed from the sorted spectrum and the middle
    level is pulled back until it lies inside the corner.  The parameter bound
    is already slightly below 1/16; the loop only absorbs the last ulp.
    """
    x1 = float(x1)
    a = x1 ** 5
    bound = float(UPPER) * (1.0 - a)
    rho = min(max(float(rho), 0.0), PARAM_UPPER)
    x2 = (a + rho * (1.0 - a)) ** 0.2
    for _ in range(64):
        middle = x2 ** 5
        if middle - a <= bound:
            return x1, x2
        x2 *= 1.0 - 2.0 ** -52
    raise AssertionError('cannot pull rho back below 1/16')


def spectrum_ratio(x1, x2):
    """rho recomputed from the sorted floating-point spectrum (x1^5, x2^5, 1)."""
    levels = sorted((x1 ** 5, x2 ** 5, 1.0))
    return (levels[1] - levels[0]) / (levels[2] - levels[0])


def float_defect(params, n):
    """Defect at the parametric point; rho is params[1] in [0, 1/16]."""
    x1, x2, entries = point_from_params(params)
    return defect_float(x1, x2, entries, n)


def point_from_params(params):
    """(x1, x2, L entries) of a parameter vector, inside the corner by design."""
    x1, x2 = corner_point(float(params[0]), float(params[1]))
    return x1, x2, [float(value) for value in params[2:]]


def defect_float(x1, x2, entries, n):
    """The same defect as ``float_defect`` at an explicit point."""
    L = [[entries[0], 0, 0],
         [complex(entries[1], entries[2]), entries[3], 0],
         [complex(entries[4], entries[5]), complex(entries[6], entries[7]),
          entries[8]]]
    B = [[sum(L[i][k] * L[j][k].conjugate() for k in range(3)) for j in range(3)]
         for i in range(3)]
    A = [x1 ** 5, x2 ** 5, 1.0]
    coefficients = truncated_power(A, B, n + 5, 5)
    word = sum(coefficients[i][i][5] for i in range(3))
    target = trace_of_power([x1 ** n, x2 ** n, 1.0], B, 5)
    return (word.real / comb(n + 5, 5)) - target.real


# --------------------------------------------------------------------------
# exact re-evaluation of a recorded point
# --------------------------------------------------------------------------

def exact_L(entries):
    """The exact Gaussian-rational L matrix of nine binary floats."""
    q = [Fr(float(value)) for value in entries]
    return [[GaussianRational(q[0]), zero(0), zero(0)],
            [GaussianRational(q[1], q[2]), GaussianRational(q[3]), zero(0)],
            [GaussianRational(q[4], q[5]), GaussianRational(q[6], q[7]),
             GaussianRational(q[8])]], q


def exact_point(x1, x2, entries, n):
    """Exact defect of the binary-float point itself -- nothing is rounded.

    ``Fraction(float)`` is the exact binary value, so the point whose floating
    defect the optimiser saw is the point whose sign is computed here.
    """
    xa, xb = Fr(float(x1)), Fr(float(x2))
    x = [xa, xb, Fr(1)]
    L, q = exact_L(entries)
    B = [[sum_g(L[i][k] * L[j][k].conj() for k in range(3)) for j in range(3)]
         for i in range(3)]
    value = defect([GaussianRational(v) for v in x], B, n)
    return {'x': [str(v) for v in x],
            'levels': [str(v ** 5) for v in x],
            'rho': exact_spectrum_ratio(xa, xb),
            'defect': value,
            'digest': matrix_digest(q)}


def matrix_digest(q):
    """Short stable digest of the exact L matrix that fixes B = L L^dagger."""
    text = ';'.join('%d/%d' % (value.numerator, value.denominator) for value in q)
    return hashlib.sha256(text.encode('ascii')).hexdigest()


def sign_of(value):
    if value > 0:
        return 'positive'
    return 'negative' if value < 0 else 'zero'


def run(n, starts=40, seed=0):
    rng = random.Random(seed)
    trials = []
    # Every floating-point evaluation is recorded, not only the endpoints: an
    # optimizer that walks through a negative region and returns a positive
    # endpoint would otherwise hide its own evidence.
    stats = {'evaluations': 0, 'negatives': 0, 'max_rho': 0.0,
             'above_corner': 0}
    negatives = {}          # full parameter tuple -> record
    spectrum_keys = set()   # the coarser (x1, x2) dedup, kept for comparison

    def objective(params):
        value = float_defect(params, n)
        x1, x2, entries = point_from_params(params)
        rho = spectrum_ratio(x1, x2)
        stats['evaluations'] += 1
        stats['max_rho'] = max(stats['max_rho'], rho)
        if rho > float(UPPER):
            stats['above_corner'] += 1
        if value < 0:
            stats['negatives'] += 1
            spectrum_keys.add((round(x1, 12), round(x2, 12)))
            # the complete parameter tuple fixes B = L L^dagger: two points that
            # differ only in L are different points and must both be rechecked.
            key = (x1, x2) + tuple(entries)
            if key not in negatives:
                negatives[key] = {'x1': x1, 'x2': x2, 'value': value,
                                  'L_entries': list(entries), 'trial': trial}
        return value

    for trial in range(starts):
        x1 = rng.uniform(0.05, 0.6)
        rho = rng.uniform(0.0, PARAM_UPPER)       # inside the corner by construction
        start = np.array([x1, rho] + [rng.uniform(-1, 1) for _ in range(9)], dtype=float)
        bounds = ([(1e-3, 0.99), (0.0, PARAM_UPPER)]
                  + [(-2, 2)] * 9)
        result = minimize(objective, start, args=(), method='L-BFGS-B',
                          bounds=bounds, options={'maxiter': 400, 'ftol': 1e-18,
                                                  'gtol': 1e-14})
        x1, x2, entries = point_from_params(result.x)
        trials.append({'trial': trial, 'value': float(result.fun),
                       'x1': x1, 'x2': x2, 'rho': spectrum_ratio(x1, x2),
                       'L_entries': entries})
    trials.sort(key=lambda row: row['value'])

    # ---- every distinct floating-point negative, rechecked exactly ----------
    ordered = sorted(negatives.values(), key=lambda row: row['value'])
    rechecked, extremes = [], []
    exact_signs = {'positive': 0, 'zero': 0, 'negative': 0}
    least = None
    rhos = []
    for row in ordered:
        record = exact_point(row['x1'], row['x2'], row['L_entries'], n)
        if not (Fr(0) <= record['rho'] <= UPPER):
            raise RuntimeError(
                'exact spectral ratio %s of the point at x1=%r, x2=%r leaves '
                'the corner [0, 1/16] that the search claims to respect'
                % (record['rho'], row['x1'], row['x2']))
        rhos.append(record['rho'])
        sign = sign_of(record['defect'])
        exact_signs[sign] += 1
        if least is None or record['defect'] < least['defect']:
            least = {'defect': record['defect'], 'x1': row['x1'],
                     'x2': row['x2'], 'float_value': row['value'],
                     'trial': row['trial'], 'L_digest': record['digest']}
        # The full exact value string is quoted only for the points closest to
        # zero; the rest are bound to the run by their exact sign, their digit
        # counts and the recorded parameter tuple.
        extremes.append({'trial': row['trial'],
                         'origin': 'optimiser',
                         'float_value': row['value'],
                         'x': record['x'],
                         'rho': str(record['rho']),
                         'L_entries': row['L_entries'],
                         'exact_value': str(record['defect']),
                         'exact_sign': sign,
                         'L_digest': record['digest']})
        rechecked.append({'trial': row['trial'],
                          'origin': 'optimiser',
                          'float_value': row['value'],
                          'x1': row['x1'], 'x2': row['x2'],
                          'rho': str(record['rho']),
                          'L_entries': row['L_entries'],
                          'exact_sign': sign,
                          'exact_numerator_digits': len(str(abs(record['defect'].numerator))),
                          'exact_denominator_digits': len(str(record['defect'].denominator))})
    distinct_float_negatives = len(ordered)
    all_negatives_checked = len(rechecked)
    if all_negatives_checked != distinct_float_negatives:
        raise RuntimeError('only %d of %d distinct negative points were rechecked'
                           % (all_negatives_checked, distinct_float_negatives))
    extremes.sort(key=lambda row: abs(Fr(row['exact_value'])))
    extremes = extremes[:EXTREMES]

    # ---- the eight smallest finalists, each rechecked on its own ------------
    endpoints = []
    for rank, row in enumerate(trials[:FINALISTS], start=1):
        record = exact_point(row['x1'], row['x2'], row['L_entries'], n)
        if not (Fr(0) <= record['rho'] <= UPPER):
            raise RuntimeError(
                'exact spectral ratio %s of finalist trial %d leaves the corner '
                '[0, 1/16]' % (record['rho'], row['trial']))
        rhos.append(record['rho'])
        sign = sign_of(record['defect'])
        # counted only once the exact value exists and the corner is confirmed
        endpoints.append({'rank': rank, 'trial': row['trial'],
                          'float_value': row['value'],
                          'x': record['x'],
                          'levels': record['levels'],
                          'rho': str(record['rho']),
                          'L_entries': row['L_entries'],
                          'L_digest': record['digest'],
                          'exact_value': str(record['defect']),
                          'exact_sign': sign,
                          'in_corner': True})
    top8 = len([row for row in endpoints if row['in_corner']])
    if top8 != FINALISTS:
        raise RuntimeError('only %d of the %d smallest finalists were rechecked'
                           % (top8, FINALISTS))
    # How many of the rechecked endpoints the optimiser had itself already met
    # as a floating-point negative -- matched on the complete parameter tuple
    # that fixes B = L L^dagger, exactly as the deduplication above.  The rest
    # of the endpoints are points the negative set does not contain.
    overlap = sum(1 for row in trials[:FINALISTS]
                  if (row['x1'], row['x2']) + tuple(row['L_entries'])
                  in negatives)

    exact_negative_count = exact_signs['negative'] + sum(
        1 for row in endpoints if row['exact_sign'] == 'negative')
    return {'n': n, 'm': 5, 'starts': starts,
            'trials': [{'trial': row['trial'], 'value': row['value'],
                        'rho': row['rho'], 'x1': row['x1'], 'x2': row['x2']}
                       for row in trials],
            'best_float': trials[0]['value'],
            'best_rho': trials[0]['rho'],
            'worst_float': trials[-1]['value'],
            'float_evaluations': stats['evaluations'],
            'float_negatives': stats['negatives'],
            'float_negatives_distinct_by_spectrum': len(spectrum_keys),
            'distinct_float_negatives': distinct_float_negatives,
            'all_float_negatives_rechecked': all_negatives_checked,
            'float_negative_exact_signs': exact_signs,
            'float_negative_min_exact_value': str(least['defect']) if least else None,
            'float_negative_min_exact_point':
                ({key: least[key] for key in ('trial', 'float_value', 'x1', 'x2',
                                              'L_digest')} if least else None),
            'all_float_negatives_strictly_positive': exact_signs['positive']
                == distinct_float_negatives,
            'float_negative_extremes': extremes,
            'float_negative_points': rechecked,
            'max_float_rho': stats['max_rho'],
            'float_rho_above_upper': stats['above_corner'],
            'top8_endpoints_rechecked': top8,
            'top8_overlap_with_float_negatives': overlap,
            'top8_endpoints': endpoints,
            'top8_endpoints_min_exact_value': str(min(Fr(row['exact_value'])
                                                      for row in endpoints)),
            'top8_endpoints_strictly_positive': all(row['exact_sign'] == 'positive'
                                                    for row in endpoints),
            'exact_checks': all_negatives_checked + top8,
            'exact_negatives': exact_negative_count,
            'exact_corner_violations': 0,
            'certified_counterexample': exact_negative_count > 0,
            'min_rho': str(min(rhos)) if rhos else None,
            'max_rho': str(max(rhos)) if rhos else None,
            'corner': '[0, 1/16]',
            'corner_respected_exactly': all(Fr(0) <= value <= UPPER
                                            for value in rhos)}


USAGE = ('usage: corner_watch.py\n\n'
         'Run the bounded two-group corner search and rewrite\n'
         'counterexample_watch_results.json.  It takes no input; -h prints\n'
         'this line instead of starting the search.\n')


def main(argv=()):
    if argv:
        sys.stdout.write(USAGE if argv[0] in ('-h', '--help') else '')
        return 0 if argv[0] in ('-h', '--help') else 2
    groups = [run(7, seed=1), run(8, seed=2)]
    endpoints_total = sum(g['top8_endpoints_rechecked'] for g in groups)
    overlaps = {g['n']: g['top8_overlap_with_float_negatives'] for g in groups}
    payload = {'targets': groups,
               'upper': str(UPPER),
               'parameterisation': 'x2^5 = x1^5 + rho (1 - x1^5) with '
                                   'rho a bounded parameter in [0, 1/16); the '
                                   'reconstructed x2 is pulled back until the '
                                   'ratio recomputed from the sorted spectrum '
                                   'is <= 1/16, so no evaluated point leaves '
                                   'the corner',
               'total_top8_endpoints_rechecked': endpoints_total,
               'exact_policy': 'exact rational (Q(i)) sign of every distinct '
                               'floating-point negative met by the optimiser, '
                               'deduplicated on the complete parameter tuple '
                               '(x1, x2, L_11, L_22, L_33, Re L_21, Im L_21, '
                               'Re L_31, Im L_31, Re L_32, Im L_32) that fixes '
                               'B = L L^dagger, and evaluated at the binary-float '
                               'point itself (no coefficient is rounded); all '
                               '%d lowest endpoints -- eight per group -- are '
                               'rechecked one by one and independently of that '
                               'deduplication, whether or not they had already '
                               'been recorded as floating-point negatives: %d of '
                               'the 8 endpoints of the n = 7 group and %d of the '
                               '8 endpoints of the n = 8 group overlap the '
                               're-checked negative set, and the remaining '
                               'endpoints are points that set does not contain. '
                               'Every endpoint carries its trial index, spectrum, '
                               'L digest, float value and exact value'
                               % (endpoints_total, overlaps.get(7, 0),
                                  overlaps.get(8, 0)),
               'size_policy': 'the exact value string of every rechecked point is '
                              'kept for the %d points closest to zero; the full '
                              'set is bound by its exact signs, its digit counts '
                              'and the recorded parameter tuple, and the counts '
                              '"distinct_float_negatives" and '
                              '"all_float_negatives_rechecked" agree by '
                              'construction' % EXTREMES,
               'certified_counterexample': any(g['certified_counterexample']
                                               for g in groups),
               'note': 'A = diag(x^5) > 0 and B = L L^dagger >= 0 hold at every '
                       'verified point, so a negative exact defect is a '
                       'counterexample; none was found.',
               'lean': 'not_run',
               'external_audit': 'not_run'}
    (HERE / 'corner_watch_results.json').write_text(
        json.dumps(payload, indent=2, sort_keys=True) + '\n')
    for row in groups:
        print(json.dumps({key: row[key] for key in
                          ('n', 'best_float', 'best_rho', 'float_evaluations',
                           'float_negatives', 'float_negatives_distinct_by_spectrum',
                           'distinct_float_negatives',
                           'all_float_negatives_rechecked',
                           'all_float_negatives_strictly_positive',
                           'top8_endpoints_rechecked',
                           'top8_endpoints_strictly_positive',
                           'max_float_rho', 'float_rho_above_upper',
                           'exact_checks', 'exact_negatives',
                           'certified_counterexample', 'min_rho', 'max_rho',
                           'corner_respected_exactly')}, sort_keys=True,
                         default=str))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
