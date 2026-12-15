#!/usr/bin/env python3
"""Zero-solver-dependency exact verifier for the Track 5A (Phase 5) certificates.

The verifier imports only the Python standard library and ``python-flint``; it
never imports cvxpy / clarabel / scs / scipy / numpy or any script that produced
the certificates.  Everything below is rebuilt from the mathematical
definitions:

* ``quartic_all_dim``   -- the all-dimension arbitrary-Hermitian-``B`` quartic
  clearing identity on the fourth-root variables, its bridge decomposition and
  the exact rational ``LDL^T`` positivity of every Gram block;
* ``spectrum_interval`` -- the three-spectrum shift-polynomial identities on
  ``rho in [0, 1]`` (both tails included) together with the exact rational Gram
  positivity of every parity block;
* ``fixed_spectrum_grid`` -- the fixed multi-spectrum reference grids.

Every certificate is replayed as data: residual identities must evaluate to the
rational number ``0`` and every ``LDL^T`` pivot must be strictly positive.

Run:
    env -u PYTHONPATH PYTHONDONTWRITEBYTECODE=1 python3 -B \
        verify_phase5_general_m.py
"""
import json
import sys
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from pathlib import Path

try:                                                     # optional accelerator
    import flint
except ImportError:                                      # pure-stdlib fallback
    flint = None

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(1000000)

HERE = Path(__file__).resolve().parent
CERTS = HERE / 'certs'


class VerificationError(AssertionError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


# --------------------------------------------------------------------------
# lossless JSON intake for the exact artefacts
# --------------------------------------------------------------------------

def reject_json_float(text):
    """Refuse a JSON float literal outright.

    ``json.loads`` maps ``1.0000000000000001`` to the float ``1.0``, and
    ``Fraction(1.0)`` then replays the tampered coefficient as the untouched
    integer ``1``: the rounding would hide the edit instead of reporting it.
    Rejecting the literal at parse time means no arithmetic ever sees it.
    """
    raise VerificationError(
        'JSON float literal %r in an exact certificate file: coefficients must '
        'be integers or rational strings' % (text,))


def reject_json_constant(text):
    raise VerificationError(
        'non-finite JSON constant %r in an exact certificate file' % (text,))


def unique_json_object(pairs):
    """Keep a repeated key from shadowing the first value it carries."""
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise VerificationError('duplicate JSON key %r' % (key,))
        obj[key] = value
    return obj


def load_exact_json(path):
    """Parse a certificate or the manifest without any lossy coercion."""
    text = Path(path).read_text()
    try:
        return json.loads(text, parse_float=reject_json_float,
                          parse_constant=reject_json_constant,
                          object_pairs_hook=unique_json_object)
    except VerificationError:
        raise
    except (ValueError, RecursionError) as exc:
        raise VerificationError('malformed JSON in %s: %s' % (path, exc))


# --------------------------------------------------------------------------
# exact multivariate arithmetic in four indeterminates
# --------------------------------------------------------------------------

ZERO = F(0)
ONE = F(1)
PZERO = {}
PONE = {(0, 0, 0, 0): ONE}
X, Y, Z, W = ({tuple(int(i == j) for i in range(4)): ONE} for j in range(4))


def padd(*polys):
    total = Counter()
    for poly in polys:
        total.update(poly)
    return {key: value for key, value in total.items() if value}


def pmul(*polys):
    result = {(0, 0, 0, 0): ONE}
    for poly in polys:
        inner = Counter()
        for left, a in result.items():
            for right, b in poly.items():
                inner[(left[0] + right[0], left[1] + right[1],
                       left[2] + right[2], left[3] + right[3])] += a * b
        result = {key: value for key, value in inner.items() if value}
    return result


def pscale(poly, scalar):
    if not scalar:
        return {}
    return {key: value * scalar for key, value in poly.items() if value * scalar}


def pperm(poly, order):
    return {tuple(key[i] for i in order): value for key, value in poly.items()}


def pstretch(poly, root):
    return {tuple(root * power for power in key): value for key, value in poly.items()}


def exact_rank(rows):
    """Exact rank over Q of an integer matrix (python-flint when available)."""
    if not rows:
        return 0
    width = len(rows[0])
    require(all(len(row) == width for row in rows), 'ragged transform')
    if flint is not None:
        return flint.fmpz_mat([[int(x) for x in row] for row in rows]).rank()
    matrix = [[F(int(x)) for x in row] for row in rows]
    rank = 0
    for column in range(width):
        pivot = next((r for r in range(rank, len(matrix)) if matrix[r][column]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        scale = matrix[rank][column]
        for below in range(rank + 1, len(matrix)):
            if matrix[below][column]:
                factor = matrix[below][column] / scale
                for c in range(column, width):
                    matrix[below][c] -= factor * matrix[rank][c]
        rank += 1
        if rank == len(matrix):
            break
    return rank


def exact_determinant(rows):
    if flint is not None:
        return int(flint.fmpz_mat([[int(x) for x in row] for row in rows]).det())
    matrix = [[F(int(x)) for x in row] for row in rows]
    size = len(matrix)
    sign = 1
    for column in range(size):
        pivot = next((r for r in range(column, size) if matrix[r][column]), None)
        if pivot is None:
            return 0
        if pivot != column:
            matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
            sign = -sign
        for below in range(column + 1, size):
            if matrix[below][column]:
                factor = matrix[below][column] / matrix[column][column]
                for c in range(column, size):
                    matrix[below][c] -= factor * matrix[column][c]
    value = F(sign)
    for i in range(size):
        value *= matrix[i][i]
    return int(value)


def compact(value):
    """Exact rational when short, otherwise a scaled float plus digit counts."""
    text = str(value)
    if len(text) <= 240:
        return text
    return {'numerator_digits': len(str(value.numerator)),
            'denominator_digits': len(str(value.denominator)),
            'decimal': float(value)}


def ldl_pivots(matrix):
    """Bareiss-free symmetric `LDL^T`; every pivot must be strictly positive."""
    work = [list(row) for row in matrix]
    pivots = []
    for i in range(len(work)):
        pivot = work[i][i]
        if not pivot > 0:
            raise VerificationError('non-positive LDL pivot %d' % i)
        pivots.append(pivot)
        for j in range(i + 1, len(work)):
            if not work[i][j]:
                continue
            factor = work[i][j] / pivot
            for l in range(j, len(work)):
                work[j][l] -= factor * work[i][l]
    return pivots


# --------------------------------------------------------------------------
# quartic: block enumeration and features
# --------------------------------------------------------------------------

def compositions(total, size):
    if size == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, size - 1):
            yield (first, *tail)


def quartic_block_specs(n, total):
    """opposite-vertex monomial blocks of `all_{n}_{total}_0.json`, in order."""
    node_weight = bool(total) or n % 2 == 0
    reduction = {'p': 1, 'x': 1, 'one': 0, 'xz': 2, 'opposite_nodes': 2}
    for c in range(total + 1):
        numerator_degree = n + c
        names = ['p' if numerator_degree % 2 else 'one']
        names.append('x' if numerator_degree % 2 else 'xz')
        if node_weight and numerator_degree >= 4 and not numerator_degree % 2:
            names.append('opposite_nodes')
        for weight in names:
            adjusted = numerator_degree - reduction[weight]
            require(adjusted % 2 == 0, 'odd monomial degree')
            parities = (None,) if weight == 'x' else (0, 1)
            for parity in parities:
                indices = tuple(
                    (i, j, k) for i, j, k in compositions(adjusted // 2, 3)
                    if (parity is None or (i >= j if parity == 0 else i > j))
                    and (parity != 0 or k or i != adjusted // 2)
                    and (parity is not None or k or i != adjusted // 2))
                if indices:
                    yield {'weight': weight, 'parity': parity, 'indices': indices,
                           'denominator_powers': (0, 0, c, 0, 0, 0, 0)}


def quartic_feature(parity, index):
    """One monomial-basis feature, in the original spectral variables a=(x^4,..)."""
    i, j, k = index
    poly = {(i, k, j, 0): ONE}
    degree = i + j + k
    if parity is None:
        return padd(poly, {(degree, 0, 0, 0): -ONE})
    if i != j:
        poly = padd(poly, {(j, k, i, 0): F((-1) ** parity)})
    if parity == 0:
        coefficient = -ONE if i != j else F(-1, 2)
        poly = padd(poly, {(degree, 0, 0, 0): coefficient,
                           (0, 0, degree, 0): coefficient})
    return poly


WEIGHT_POLYS = {
    'one': PONE,
    'p': {(1, 0, 0, 0): F(1, 2), (0, 0, 1, 0): F(1, 2)},
    'xz': {(1, 0, 1, 0): ONE},
    'opposite_nodes': {(0, 1, 0, 1): ONE},
    'x': {(1, 0, 0, 0): ONE},
}


def bridge_families(n):
    """The radical bridge as explicit opposite-vertex squares on (x, y, z, w)."""
    q, r = divmod(n, 4)
    simple = [[(1, 1, 0, 1), (0, 1, 1, -1)],
              [(0, 2, 0, 1), (1, 0, 1, -1)],
              [(2, 0, 0, 1), (0, 0, 2, -1)]]
    if r == 2:
        simple = [[(2, 0, 2, 1), (0, 4, 0, -1)], [(2, 2, 0, 1), (0, 2, 2, -1)]]
    if r == 3:
        simple = [[(2 - i, 4 - j, 2 - k, c) for i, j, k, c in family]
                  for family in simple]
    weight = F(comb(n + 3, 3), 2)
    families = [[(i + 2 * q, j + 4 * q, k + 2 * q, c) for i, j, k, c in family]
                for family in simple]
    return families, weight


def quartic_target(n):
    target = {(4 * a, 4 * b, 4 * c, 4 * (n - a - b - c)): F(2)
              for a in range(n + 1) for b in range(n + 1 - a)
              for c in range(n + 1 - a - b)}
    key = (n, n, n, n)
    target[key] = target.get(key, ZERO) - 2 * comb(n + 3, 3)
    return {key: value for key, value in target.items() if value}


def verify_quartic(cert):
    n, total = cert['n'], cert['total']
    require(cert.get('local', 0) == 0 and cert.get('root', 1) == 1, 'unsupported variant')
    require(total == 1 - n % 2, 'denominator total disagrees with parity of n')
    den = PONE if total == 0 else pscale(padd(X, Y, Z, W), F(1, 4))
    specs = list(quartic_block_specs(n, total))
    transforms = cert['transform']
    require(len(transforms) == len(specs), 'block count')

    values = iter(map(F, cert['grams']))
    pivots = []
    total_rank = 0
    square_determinants = []
    running = {}
    for spec, transform in zip(specs, transforms):
        features = [quartic_feature(spec['parity'], ix) for ix in spec['indices']]
        require(len(transform) <= len(features), 'transform wider than basis')
        for row in transform:
            require(len(row) == len(features),
                    'transform row width %d != basis dimension %d'
                    % (len(row), len(features)))
            require(all(type(entry) is int for entry in row),
                    'non-integer transform entry (silent float coercion)')
        rank = exact_rank(transform)
        require(rank == len(transform),
                'transform not of full row rank: %d < %d' % (rank, len(transform)))
        total_rank += rank
        if len(transform) == len(features):
            square_determinants.append(exact_determinant(transform))
            require(square_determinants[-1] != 0, 'singular square transform')
        features = [padd(*(pscale(feature, F(a))
                           for a, feature in zip(row, features) if a))
                    for row in transform]
        size = len(features)
        require(size > 0, 'empty block')
        matrix = [[ZERO] * size for _ in range(size)]
        for i in range(size):
            for j in range(i + 1):
                matrix[i][j] = matrix[j][i] = next(values)
        pivots += ldl_pivots(matrix)
        pair = padd(*(pmul(feature,
                           pperm(padd(*(pscale(g, c) for g, c in zip(features, row))),
                                 (0, 3, 2, 1)))
                       for feature, row in zip(features, matrix)))
        pair = pmul(pair, WEIGHT_POLYS[spec['weight']])
        if spec['weight'] == 'x':
            pair = padd(pair, pperm(pair, (2, 1, 0, 3)))
        if total > spec['denominator_powers'][2]:
            pair = pmul(pair, den)
        running = padd(running, pair, pperm(pair, (1, 2, 3, 0)))
    require(next(values, None) is None, 'surplus Gram entries')

    correction = {}
    bridge_pivots = 0
    if n % 4:
        families, weight = bridge_families(n)
        require(weight > 0, 'non-positive bridge weight')
        for family in families:
            poly = padd(*({(a, b, c, 0): F(value)} for a, b, c, value in family))
            pivots.append(weight)
            bridge_pivots += 1
            poly = pscale(pmul(poly, pperm(poly, (0, 3, 2, 1))), weight)
            correction = padd(correction, poly, pperm(poly, (1, 2, 3, 0)))

    target = quartic_target(n)
    residual = padd(pstretch(running, 4),
                    pmul(pstretch(den, 4), padd(correction, pscale(target, -1))))
    require(not residual, 'nonzero clearing residual: %r' % (sorted(residual.items())[:3],))
    require(all(p > 0 for p in pivots), 'non-positive pivot')
    return {'kind': 'quartic_all_dim', 'n': n, 'total': total,
            'blocks': len(specs), 'bridge_blocks': bridge_pivots,
            'transform_row_rank_total': total_rank,
            'square_transform_determinants_nonzero': len(square_determinants),
            'positive_pivots': len(pivots),
            'min_pivot': compact(min(pivots)),
            'target_monomials': len(target),
            'polynomial_residual_terms': 0}


# --------------------------------------------------------------------------
# three-spectrum interval certificates
# --------------------------------------------------------------------------

def spectrum_basis(a, c, paths, m, k, side, L, variant, low):
    """Coalescing-spectrum projected path basis, rebuilt from the definition.

    Yields ``(parity, [row per path])`` where each row maps shift degrees to
    rational weights; the columns are the Taylor modes of the short paths.
    """
    for p in paths:
        short = all(i != 2 for i in (a, c) + p)
        if short:
            e = low if side == 'L' else 2
        else:
            e = 2 * p.count(1)
            if m == 6 and variant in (9, 10) and 1 in p:
                if c != 2 or (a != 2 and p == (1, 2)):
                    e = 1 if k == 3 else 2
                elif a == 2:
                    e = (1 if variant == 9 else 2) * p.count(1)
                elif p == (2, 1):
                    e = 1
                else:
                    e = 2 if k == 3 else 3 if k == 4 or (k == 5 and p == (1, 0)) else 4
            if m == 5 and side == 'L' and low > 2 and 1 in p:
                if a != 2:
                    e = {3: (2, 1), 4: (2, 2), 5: (2, 1), 6: (3, 2),
                         7: (4, 2), 8: (4, 2)}[low][int(p == (2, 1))]
                    if variant in (37, 38) and p == (1, 2):
                        e = 3
                elif 2 in p:
                    e = 1 if low <= 5 or (p == (1, 2) and variant in (35, 37)) else 2
                elif low == 7 and p == (1, 1):
                    e = 5
                else:
                    e = (low + 2) // 2
        for j in range(e, k + 1):
            row = []
            for q in paths:
                allowed = q == p if short else all(x == y or (x, y) == (0, 1)
                                                   for x, y in zip(p, q))
                entry = {j: ONE} if allowed else {}
                if (m == 6 and variant in (9, 10) and k >= 4 and a != 2 and c == 2
                        and p == (0, 0) and 2 not in q and j <= int(k >= 5)):
                    entry[j + 2] = F(q.count(1), L)
                if m == 5 and side == 'L' and low >= 4:
                    if a == 2 and p == (0, 0) and 2 not in q:
                        if j + 2 < (low + 2) // 2:
                            entry[j + 2] = F(q.count(1), L)
                        if low >= 8 and j == 0:
                            entry[4] = F(comb(q.count(1) + 1, 2) - L * q.count(1), L * L)
                        if low == 7 and q == (1, 1) and j in (0, 2):
                            entry[4] = F(2 - L, L * L) if not j else F(1, L)
                    if low == 7 and a == 2 and p == (1, 0) and j == 4:
                        entry = {4: int(q == (1, 0))}
                    if variant == 31 and a != 2 and p == (0, 2) and j == 0:
                        # exact Taylor correction of the probe model
                        # (phase5_design/probes_5a/tails.py, variant==31): the
                        # whole degree-2 slice of this row is the (1,2)-path
                        # indicator divided by L, at every low >= 4 -- not only
                        # from low >= 6 as in the earlier transcription.
                        entry[2] = F(int(q == (1, 2)), L)
                    elif low >= 6 and a != 2 and p == (0, 2) and q == (1, 2) \
                            and j <= int(low >= 7):
                        entry[j + 2] = F(1, L)
                if any(degree > k or (degree - j) % 2 for degree in entry):
                    raise VerificationError('parity of a Taylor mode')
                row.append(entry)
            yield j % 2, row


@lru_cache(maxsize=None)
def shift_target(g, n, m, k):
    """[s^{n-k}] of h_n(s+g) minus the near-balanced reference, exactly."""
    h = sum(prod(g[i] for i in ix) for ix in combinations_with_replacement(range(m), k))
    q, r = divmod(n, m)
    reference = 0
    for choice in combinations(range(m), r):
        pool = g * q + tuple(g[i] for i in choice)
        reference += sum(prod(b) for b in combinations(pool, k))
    return comb(m, r) * comb(n + m - 1, n - k) * h - comb(n + m - 1, m - 1) * reference


def interval_blocks(m, k, side, L, variant, low, streams):
    """Consume the Gram stream and return every labelled parity block."""
    anchors = ([(i, i) for i in range(3)] if m == 5
               else list(combinations_with_replacement(range(3), 2)))
    blocks, pivots = [], []
    for a, c in anchors:
        paths = [p for p in product(range(3), repeat=2) if len(set((a, c) + p)) > 1]
        features = list(spectrum_basis(a, c, paths, m, k, side, L, variant, low))
        for parity in (0, 1):
            columns = [row for mode, row in features if mode == parity]
            if not columns:
                continue
            size = len(columns)
            matrix = [[ZERO] * size for _ in range(size)]
            for i in range(size):
                for j in range(i + 1):
                    matrix[i][j] = matrix[j][i] = next(streams)
            pivots += ldl_pivots(matrix)
            blocks.append((a, c, paths, columns, matrix))
    require(next(streams, None) is None, 'surplus Gram entries')
    return blocks, pivots


def canonical_terms(record, n):
    """Rebuild the shift-polynomial target from the record metadata alone.

    The certificate is never trusted for its own target.  With a Pólya
    multiplier ``(s^2 + lam t)^b`` the expansion is fixed by ``(j, b, lam)``:
    the ``h``-th factor contributes ``s^2`` (shift ``-2``) or ``lam t`` (one
    extra power of ``y``).  Without a multiplier the target is the single term
    ``y^0`` at shift ``k``.
    """
    k = record['k']
    if not any(key in record for key in ('j', 'b', 'lam')):
        return [[k, 0, ONE]]
    for key in ('j', 'b', 'lam'):
        require(key in record, 'incomplete Polya metadata (missing %r)' % key)
    j, b, lam = record['j'], record['b'], F(record['lam'])
    require(type(j) is int and type(b) is int, 'non-integer Polya indices')
    require(b >= 0 and lam > 0, 'invalid Polya multiplier')
    raw = [(j - 2 * h, h, F(comb(b, h)) * lam ** h) for h in range(b + 1)
           if 2 <= j - 2 * h <= n]
    require(bool(raw), 'empty Polya expansion for (j=%d, b=%d)' % (j, b))
    origin = min(power for _, power, _ in raw)
    terms = []
    for shift, power, weight in raw:
        require(weight == F(comb(b, power)) * lam ** power,
                'Polya coefficient is not binom(b, h) lam^h')
        terms.append([shift, power - origin, weight])
    require(max(shift + power for shift, power, _ in terms) == k,
            'expanded top shift differs from k')
    require(min(shift + power for shift, power, _ in terms) == record.get('low', k),
            'expanded bottom shift differs from low')
    return terms


def verify_interval(cert):
    m, n = cert['m'], cert['n']
    require(cert.get('side') in ('L', 'R'), 'unknown certificate side')
    results = []
    keys = set()
    for record in cert['records']:
        k, side = record['k'], record['side']
        L, variant = F(record['L']), record['variant']
        low = record.get('low', k)
        require(record.get('extra', 0) == 0, 'nonzero extra shift')
        require(side == cert['side'], 'record side disagrees with certificate side')
        require(record.get('m', m) == m and record.get('n', n) == n,
                'record (m, n) disagrees with the certificate')
        require(L >= 1, 'multiplier length below 1')
        key = (k, side, str(L), variant, low, record.get('j'), record.get('b'),
               str(record.get('lam')))
        require(key not in keys, 'duplicate interval record %r' % (key,))
        keys.add(key)

        expected = canonical_terms(record, n)
        given = record.get('terms', [[k, 0, ONE]])
        require(len(given) == len(expected),
                'term count %d differs from the canonical target %d'
                % (len(given), len(expected)))
        for got, want in zip(given, expected):
            require(len(got) == 3, 'malformed term %r' % (got,))
            shift, power, weight = got
            require(type(shift) is int and type(power) is int,
                    'non-integer term index in %r' % (got,))
            require(shift >= 0 and power >= 0, 'negative term index %r' % (got,))
            require(shift + power <= k,
                    'term %r breaks the degree bound shift + power <= k = %d'
                    % (got, k))
            require([shift, power, F(weight)] == want,
                    'term %r disagrees with the canonical target %r'
                    % (got, [want[0], want[1], str(want[2])]))

        covers = (F(0), 1 / L) if side == 'L' else (1 - 1 / L, F(1))
        require(F(0) <= covers[0] <= covers[1] <= F(1),
                'covered interval leaves [0, 1]')

        # The k + 1 nodes t = 0..k give k + 1 distinct y in [0, 1/L], which pin a
        # target of degree <= k in y.  The node t = k + 1 is an extra witness
        # outside that set: a certificate carrying a higher-degree term fails
        # there even if its term list were trusted.
        node_count = k + 2
        nodes = [F(t * t, 1) / (L * (1 + t * t)) for t in range(node_count)]
        require(all(F(0) <= y <= 1 / L for y in nodes),
                'interpolation node outside the covered interval')
        require(len(set(nodes)) == node_count, 'interpolation nodes not distinct')

        values = iter(map(F, record['grams']))
        blocks, pivots = interval_blocks(m, k, side, L, variant, low, values)
        evaluations = 0
        for t, y in enumerate(nodes):
            g = (F(0), y, F(1)) if side == 'L' else (F(1), 1 - y, F(0))
            table = {}
            vectors = []
            for a, c, paths, columns, matrix in blocks:
                values_at = [[sum(weight * t ** degree for degree, weight in row[j].items())
                              for row in columns] for j in range(len(paths))]
                vectors.append((a, c, paths, matrix, values_at))
            for a, c, paths, matrix, values_at in vectors:
                for p, left in zip(paths, values_at):
                    image = [sum(x * b for x, b in zip(left, line) if x and b)
                             for line in matrix]
                    for q, right in zip(paths, values_at):
                        word = (a,) + p + ((c,) if m == 6 else ()) + q[::-1]
                        value = sum(x * b for x, b in zip(image, right) if x and b)
                        table[word] = table.get(word, ZERO) + value
                        if a != c:
                            rotated = word[3:] + word[:3]
                            table[rotated] = table.get(rotated, ZERO) + value
            terms = record.get('terms', [[k, 0, 1]])
            for word in product(range(3), repeat=m):
                levels = tuple(sorted(g[j] for j in word))
                rhs = sum(F(c) * y ** h * shift_target(levels, n, m, j)
                          for j, h, c in terms) * m * (1 + t * t) ** k
                lhs = sum(table.get(word[i:] + word[:i], ZERO) for i in range(m))
                require(lhs == rhs,
                        'shift identity at t=%d, word=%r: %s != %s'
                        % (t, word, lhs, rhs))
                evaluations += 1
        results.append({'k': k, 'side': side, 'L': str(L), 'variant': variant,
                        'low': low, 'j': record.get('j'), 'b': record.get('b'),
                        'lam': record.get('lam'),
                        'covers': [str(covers[0]), str(covers[1])],
                        'nodes': node_count, 'gram_blocks': len(blocks),
                        'positive_pivots': len(pivots),
                        'min_pivot': compact(min(pivots)),
                        'word_evaluations': evaluations,
                        'polynomial_residual_terms': 0})
    totals = {'k': [r['k'] for r in results],
              'positive_pivots': sum(r['positive_pivots'] for r in results),
              'word_evaluations': sum(r['word_evaluations'] for r in results),
              'gram_blocks': sum(r['gram_blocks'] for r in results)}
    return {'kind': 'spectrum_interval', 'm': m, 'n': n, 'side': cert['side'],
            'records': results, 'totals': totals}


# --------------------------------------------------------------------------
# fixed multi-spectrum reference grids
# --------------------------------------------------------------------------

def verify_fixed(cert):
    results = []
    for record in cert['records']:
        m = record['m']
        a = record['A']
        d = len(a)
        require(record.get('side') == 'fixed', 'fixed grid record side')
        require(record.get('n') == m and record.get('k') == m,
                'fixed grid metadata must carry n = k = m = %d' % m)
        require(d >= 2, 'grid needs at least two spectrum levels')
        require(a == sorted(a), 'grid levels not sorted')
        require(len(set(a)) == d, 'repeated grid level')
        require(all(type(x) is int for x in a), 'non-integer grid level')
        values = iter(map(F, record['grams']))
        pivots = []
        table = {}
        anchors = ([(i, i) for i in range(d)] if m == 5
                   else list(combinations_with_replacement(range(d), 2)))
        for i, j in anchors:
            paths = [p for p in product(range(d), repeat=2) if len(set((i, j) + p)) > 1]
            size = len(paths)
            matrix = [[ZERO] * size for _ in range(size)]
            for l in range(size):
                for h in range(l + 1):
                    matrix[l][h] = matrix[h][l] = next(values)
            pivots += ldl_pivots(matrix)
            for l, p in enumerate(paths):
                for h, q in enumerate(paths):
                    word = (i,) + p + ((j,) if m == 6 else ()) + q[::-1]
                    value = matrix[l][h]
                    if 'scale' in record:
                        value *= 2 / (2 + F(sum(a[b] for b in p + q),
                                            record['scale'] * max(a)))
                    table[word] = value
                    if i != j:
                        table[word[3:] + word[:3]] = value
        require(next(values, None) is None, 'surplus Gram entries')
        for word in product(range(d), repeat=m):
            rhs = shift_target(tuple(sorted(a[i] for i in word)), m, m, m)
            lhs = sum(table.get(word[i:] + word[:i], ZERO) for i in range(m))
            require(lhs == m * rhs, 'fixed grid identity %r' % (word,))
        results.append({'grid': record.get('grid'), 'm': m, 'levels': d,
                        'A': a, 'scaled_schur': 'scale' in record,
                        'positive_pivots': len(pivots),
                        'min_pivot': compact(min(pivots)),
                        'words': d ** m,
                        'polynomial_residual_terms': 0})
    return {'kind': 'fixed_spectrum_grid', 'records': results,
            'totals': {'positive_pivots': sum(r['positive_pivots'] for r in results),
                       'words': sum(r['words'] for r in results)}}


# --------------------------------------------------------------------------
# driver
# --------------------------------------------------------------------------

VERIFIERS = {'quartic_all_dim': verify_quartic,
             'spectrum_interval': verify_interval,
             'fixed_spectrum_grid': verify_fixed}

QUARTIC_ORDERS = tuple(range(17, 37))

INTERVAL_SHIFTS = {(6, 6): tuple(range(2, 7)),
                   (5, 6): tuple(range(2, 7)),
                   (5, 7): tuple(range(2, 8)),
                   (5, 8): tuple(range(2, 9))}

CLOSED_SPECTRA = ((6, 6), (5, 6))

# The extension groups keep two SEPARATE coverage tables, because the two
# kinds of record prove different statements and merging them by shift degree
# would claim more than the certificates say.
#
# (1) Single-shift coverage: only a record whose canonical target is the single
#     term [k, 0, 1] states the standalone inequality W_k >= 0.  On the left
#     corner (L = 16, rho in [0, 1/16]) that is only k = 2 and k = 3 for both
#     n; the right blocks contribute [1/16, 1] for k = 4, [1/8, 1] for n = 7
#     with k = 5,6,7 and for n = 8 with k = 5, and [1/4, 1] for n = 8 with
#     k = 6,7,8.  Per shift
#     degree k this table is the merged union of those two sources, exactly as
#     recomputed below from certs/extensions/e65_n{7,8}_R.json together with
#     the adopted left-corner blocks.
EXTENSION_SINGLE_SHIFT_COVERAGE = {
    7: {2: [['0', '1']],
        3: [['0', '1']],
        4: [['1/16', '1']],
        5: [['1/8', '1']],
        6: [['1/8', '1']],
        7: [['1/8', '1']]},
    8: {2: [['0', '1']],
        3: [['0', '1']],
        4: [['1/16', '1']],
        5: [['1/8', '1']],
        6: [['1/4', '1']],
        7: [['1/4', '1']],
        8: [['1/4', '1']]},
}

# (2) Multiplier-combination coverage: every left-corner record whose canonical
#     expansion carries more than the single term [k, 0, 1] proves a positive
#     Pólya multiplier combination -- ``W_4 + t W_2 >= 0`` and the like -- and
#     nothing about any one shift on its own.  Each entry is pinned with its
#     exact expansion and covered interval, indexed by (b, lam, j) and carrying
#     the shift degree k it tops out at, so no combination can be re-read as
#     standalone ``W_k >= 0`` coverage on the left corner for k >= 4.
EXTENSION_MULTIPLIER_COMBINATION_COVERAGE = {
    7: [
        {'b': 1, 'lam': '1', 'j': 4, 'k': 4, 'covers': [['0', '1/16']],
         'terms': [[4, 0, '1'], [2, 1, '1']]},
        {'b': 1, 'lam': '2', 'j': 4, 'k': 4, 'covers': [['0', '1/16']],
         'terms': [[4, 0, '1'], [2, 1, '2']]},
        {'b': 1, 'lam': '2', 'j': 5, 'k': 5, 'covers': [['0', '1/16']],
         'terms': [[5, 0, '1'], [3, 1, '2']]},
        {'b': 2, 'lam': '1', 'j': 4, 'k': 4, 'covers': [['0', '1/16']],
         'terms': [[4, 0, '1'], [2, 1, '2']]},
        {'b': 2, 'lam': '1', 'j': 5, 'k': 5, 'covers': [['0', '1/16']],
         'terms': [[5, 0, '1'], [3, 1, '2']]},
        {'b': 2, 'lam': '1', 'j': 7, 'k': 7, 'covers': [['0', '1/16']],
         'terms': [[7, 0, '1'], [5, 1, '2'], [3, 2, '1']]},
        {'b': 2, 'lam': '2', 'j': 4, 'k': 4, 'covers': [['0', '1/16']],
         'terms': [[4, 0, '1'], [2, 1, '4']]},
        {'b': 2, 'lam': '2', 'j': 8, 'k': 6, 'covers': [['0', '1/16']],
         'terms': [[6, 0, '4'], [4, 1, '4']]},
    ],
    8: [
        {'b': 1, 'lam': '1', 'j': 4, 'k': 4, 'covers': [['0', '1/16']],
         'terms': [[4, 0, '1'], [2, 1, '1']]},
        {'b': 1, 'lam': '1', 'j': 5, 'k': 5, 'covers': [['0', '1/16']],
         'terms': [[5, 0, '1'], [3, 1, '1']]},
        {'b': 1, 'lam': '1', 'j': 6, 'k': 6, 'covers': [['0', '1/16']],
         'terms': [[6, 0, '1'], [4, 1, '1']]},
        {'b': 1, 'lam': '2', 'j': 4, 'k': 4, 'covers': [['0', '1/16']],
         'terms': [[4, 0, '1'], [2, 1, '2']]},
        {'b': 1, 'lam': '2', 'j': 6, 'k': 6, 'covers': [['0', '1/16']],
         'terms': [[6, 0, '1'], [4, 1, '2']]},
        {'b': 2, 'lam': '1', 'j': 4, 'k': 4, 'covers': [['0', '1/16']],
         'terms': [[4, 0, '1'], [2, 1, '2']]},
        {'b': 2, 'lam': '2', 'j': 4, 'k': 4, 'covers': [['0', '1/16']],
         'terms': [[4, 0, '1'], [2, 1, '4']]},
        {'b': 2, 'lam': '2', 'j': 6, 'k': 6, 'covers': [['0', '1/16']],
         'terms': [[6, 0, '1'], [4, 1, '4'], [2, 2, '4']]},
    ],
}

# per (multiplier exponent b, Pólya parameter lam): the certified top shifts
# j of the left-corner family, against the required set 2 <= j <= n + 2b.
LEFT_CORNER_FAMILIES = {
    7: {'1/1': {'open_shifts': [5, 6, 7, 8, 9], 'required_max_shift': 9,
                'verified_shifts': [2, 3, 4]},
        '1/2': {'open_shifts': [6, 7, 8, 9], 'required_max_shift': 9,
                'verified_shifts': [2, 3, 4, 5]},
        '2/1': {'open_shifts': [6, 8, 9, 10, 11], 'required_max_shift': 11,
                'verified_shifts': [2, 3, 4, 5, 7]},
        '2/2': {'open_shifts': [5, 6, 7, 9, 10, 11], 'required_max_shift': 11,
                'verified_shifts': [2, 3, 4, 8]}},
    8: {'1/1': {'open_shifts': [7, 8, 9, 10], 'required_max_shift': 10,
                'verified_shifts': [2, 3, 4, 5, 6]},
        '1/2': {'open_shifts': [5, 7, 8, 9, 10], 'required_max_shift': 10,
                'verified_shifts': [2, 3, 4, 6]},
        '2/1': {'open_shifts': [5, 6, 7, 8, 9, 10, 11, 12], 'required_max_shift': 12,
                'verified_shifts': [2, 3, 4]},
        '2/2': {'open_shifts': [5, 7, 8, 9, 10, 11, 12], 'required_max_shift': 12,
                'verified_shifts': [2, 3, 4, 6]}},
}

ACCEPTANCE = {
    ('quartic_all_dim', 'certificates'): 16,
    ('quartic_all_dim', 'positive_pivots'): 3016,
    ('quartic_all_dim', 'target_monomials'): 54072,
    ('spectrum_interval', '6,6', 'positive_pivots'): 1792,
    ('spectrum_interval', '6,6', 'word_evaluations'): 43740,
    ('spectrum_interval', '5,6', 'positive_pivots'): 1059,
    ('spectrum_interval', '5,6', 'word_evaluations'): 18225,
}

# record counts of the two partial quintic groups (right blocks plus the
# adopted left-corner blocks); the per-shift coverage is pinned separately above.
EXTENSION_RECORDS = {7: 22, 8: 23}

# the exact fixed-spectrum records: (grid label, m, spectrum size, levels,
# scaled-Schubert flag).  Pinned as a set so that a duplicated record, a
# dropped record or a relabelled grid fails even when the count still matches.
FIXED_GRID_KEYS = sorted([
    ('even', 6, 3, (0, 1, 32), False),
    ('even', 6, 3, (0, 1, 128), False),
    ('even', 6, 3, (0, 31, 32), False),
    ('even', 6, 3, (0, 127, 128), False),
    ('even', 6, 3, (0, 1023, 1024), False),
    ('even', 6, 4, (1, 2, 9, 43), False),
    ('even', 6, 4, (0, 1, 8, 17), False),
    ('even', 6, 5, (1, 2, 4, 8, 16), False),
    ('even', 6, 5, (0, 1, 2, 7, 13), False),
    ('odd', 5, 5, (0, 1, 3, 11, 19), False),
    ('odd', 5, 5, (1, 2, 4, 8, 16), False),
    ('odd', 5, 5, (0, 1, 2, 3, 100), False),
    ('odd', 5, 5, (2, 3, 7, 15, 31), False),
    ('schur', 6, 3, (0, 1, 32), True),
    ('schur', 6, 3, (0, 31, 32), True),
    ('schur', 6, 4, (1, 2, 9, 43), True),
    ('schur', 6, 5, (1, 2, 4, 8, 16), True),
])


def record_span(record):
    """The exact rho-interval a record covers, from its own (side, L)."""
    L = F(record['L'])
    return (F(0), 1 / L) if record['side'] == 'L' else (1 - 1 / L, F(1))


def merged_intervals(spans):
    """Sorted union of exact intervals, as [`low`, `high`] rational strings."""
    spans = sorted(spans)
    out = [list(spans[0])]
    for lo, hi in spans[1:]:
        if lo <= out[-1][1]:
            out[-1][1] = max(out[-1][1], hi)
        else:
            out.append([lo, hi])
    return [[str(a), str(b)] for a, b in out]


def coverage_by_shift(records):
    """Merged rho-intervals covered by ``records``, per shift degree.

    Purely descriptive: a shift need not reach either endpoint, so the result
    states exactly what is covered and nothing more.  The closed groups assert
    full coverage separately (together with one common Polya family per half
    interval); the extension groups never quote this table, because merging a
    standalone record with a multiplier combination would read the combination
    as standalone ``W_k >= 0`` coverage -- see ``single_shift_coverage`` and
    ``multiplier_combination_coverage``.
    """
    spans = {}
    for record in records:
        spans.setdefault(record['k'], []).append(record_span(record))
    return {k: merged_intervals(items) for k, items in spans.items()}


def record_terms(record, n):
    """``canonical_terms`` of a log record.

    A plain record carries the Pólya fields as ``null`` rather than omitting
    them, so they are dropped here before the expansion is rebuilt: presence of
    the key with a null value is not Pólya metadata.
    """
    meta = {'k': record['k']}
    for key in ('j', 'b', 'lam', 'low'):
        if record.get(key) is not None:
            meta[key] = record[key]
    return canonical_terms(meta, n)


def single_shift_coverage(records, n):
    """Merged rho-intervals per shift degree, standalone ``W_k >= 0`` only.

    A record states ``W_k >= 0`` on its interval only when its canonical target
    is the single term ``[k, 0, 1]``; the left corner is therefore carried by
    ``k in {2, 3}`` alone, while the right blocks cover ``[1/16, 1]`` for k = 4,
    ``[1/8, 1]`` for n = 7 with k = 5,6,7 and for n = 8 with k = 5, and
    ``[1/4, 1]`` for n = 8 with k = 6,7,8.  Every other record is a multiplier
    combination and is
    reported by ``multiplier_combination_coverage`` instead.
    """
    spans = {}
    for record in records:
        if record_terms(record, n) != [[record['k'], 0, ONE]]:
            continue
        spans.setdefault(record['k'], []).append(record_span(record))
    return {k: merged_intervals(items) for k, items in sorted(spans.items())}


def multiplier_combination_coverage(records, n):
    """Every record that proves a Polya multiplier combination, and only that.

    The canonical expansion of such a record carries more than the single term
    ``[k, 0, 1]``: it proves, for example, ``W_4 + t W_2 >= 0`` on its interval
    and says nothing about ``W_4 >= 0`` alone.  The table is indexed by the
    complete multiplier key ``(b, lam, j)`` and keeps the expansion and the
    covered interval, so a combination can never be quoted as standalone
    single-shift coverage.
    """
    out = []
    for record in records:
        terms = record_terms(record, n)
        if terms == [[record['k'], 0, ONE]]:
            continue
        b = record.get('b')
        lam = str(record.get('lam'))
        require(type(b) is int and b >= 1,
                'multi-shift record without a positive Polya exponent')
        require(lam in ('1', '2'), 'unexpected Polya parameter')
        require(type(record.get('j')) is int,
                'multi-shift record without a top shift j')
        out.append({'b': b, 'lam': lam, 'j': record['j'], 'k': record['k'],
                    'terms': [[shift, power, str(weight)]
                              for shift, power, weight in terms],
                    'covers': merged_intervals([record_span(record)])})
    out.sort(key=lambda item: (item['b'], item['lam'], item['j']))
    return out


def left_corner_families(records, n):
    """Certified vs required top shifts per (multiplier exponent, lam)."""
    families = {}
    for record in records:
        require(record['side'] == 'L', 'left-corner block with a right side')
        b = record.get('b')
        require(type(b) is int, 'left-corner block without a Pólya exponent')
        lam = str(record.get('lam'))
        require(lam in ('1', '2'), 'unexpected Pólya parameter')
        families.setdefault((b, lam), set()).add(record['j'])
    out = {}
    for (b, lam), shifts in sorted(families.items()):
        span = n + 2 * b
        required = list(range(2, span + 1))
        require(all(j in required for j in shifts),
                'left-corner shift outside [2, n + 2b] for b = %d' % b)
        out['%d/%s' % (b, lam)] = {
            'required_max_shift': span,
            'verified_shifts': sorted(shifts),
            'open_shifts': [j for j in required if j not in shifts]}
    return out


def closing_families(records, n):
    """One common Pólya family per closed half-interval.

    Certificates with different multipliers ``(s^2 + lam t)^b`` prove
    different polynomials, so merging their covered intervals says nothing
    about any one of them: ``(s^2 + lam t)^b * W`` for ``b > 0`` versus
    ``W`` for ``b = 0``.  A half-interval is closed only when a single
    ``(b, lam)`` family certifies every required top shift
    ``j = 2 .. n + 2b``; a record without Pólya metadata counts as the
    ``(0, 0)`` family with ``j`` read off its shift degree ``k``.
    """
    out = {}
    for side in ('L', 'R'):
        items = [rec for rec in records if rec['side'] == side]
        require(items, 'closed half-interval with no %s record' % side)
        require({rec['L'] for rec in items} == {'2'},
                'closed half-interval must sit at L = 2')
        families = {}
        for rec in items:
            b = rec.get('b') or 0
            lam = str(rec.get('lam')) if b else '0'
            index = rec['k'] if rec.get('j') is None else rec['j']
            families.setdefault((b, lam), set()).add(index)
        closing = []
        for (b, lam), shifts in sorted(families.items()):
            required = set(range(2, n + 2 * b + 1))
            if required <= shifts:
                closing.append({'b': b, 'lam': lam,
                                'required_max_shift': n + 2 * b,
                                'verified_shifts': sorted(required)})
        require(closing,
                'the %s half-interval is closed only by mixing Pólya '
                'families across j: %r'
                % (side, {('%d/%s' % key): sorted(value)
                          for key, value in sorted(families.items())}))
        out[side] = closing
    return out


def certificate_files():
    """Every regular file below certs/, only the top-level manifest exempt."""
    return sorted(path.relative_to(CERTS).as_posix()
                  for path in CERTS.rglob('*')
                  if path.is_file()
                  and path.relative_to(CERTS).as_posix() != 'manifest.json')


def fixed_grid_keys(records):
    """Uniqueness and the exact pinned key set of the fixed-spectrum records.

    A count alone accepts a certificate that repeats one grid and drops
    another.  The ``(n, m, levels)`` triple alone collides -- the scaled Schur
    grid and the unscaled even grid both carry ``(6, 6, (0, 1, 32))`` -- so
    the key also carries the grid label and the scaling flag.
    """
    keys = [(rec['grid'], rec['m'], rec['levels'], tuple(rec['A']),
             rec['scaled_schur']) for rec in records]
    require(len(set(keys)) == len(keys),
            'duplicate fixed-spectrum record: %r'
            % ([key for key, count in Counter(keys).items() if count > 1],))
    require(sorted(keys) == FIXED_GRID_KEYS,
            'fixed-spectrum key set differs from the pinned table '
            '(missing %r, unexpected %r)'
            % (sorted(set(FIXED_GRID_KEYS) - set(keys)),
               sorted(set(keys) - set(FIXED_GRID_KEYS))))
    return keys


def declared_blocks(payload):
    """The Pólya metadata of every record of one certificate file."""
    return [{'side': payload['side'], 'k': rec['k'],
             'j': rec.get('j'), 'b': rec.get('b'), 'lam': rec.get('lam'),
             'L': str(F(rec['L']))}
            for rec in payload['records']]


def preflight():
    """Metadata-only gates, replayed before any Gram data is evaluated.

    Certificate files whose declarations already violate a gate fail here in
    seconds; the same gates run again on the verified results afterwards.
    """
    for m, n in CLOSED_SPECTRA:
        name = 'three_level_e%d%d' % (n, m)
        blocks = []
        for side in ('L', 'R'):
            payload = load_exact_json(CERTS / name / ('%s.json' % side))
            require(payload.get('side') == side and payload.get('m') == m
                    and payload.get('n') == n,
                    'declared metadata of %s/%s.json disagrees with the file '
                    'name' % (name, side))
            blocks.extend(declared_blocks(payload))
        require(len(blocks) == len({(blk['side'], blk['k'], blk['j'], blk['b'],
                                     str(blk['lam']), blk['L'])
                                    for blk in blocks}),
                'repeated block in %s' % name)
        closing_families(blocks, n)
    grids = load_exact_json(CERTS / 'extensions' / 'fixed_grids.json')
    fixed_grid_keys([{'grid': rec.get('grid'), 'm': rec['m'],
                      'levels': len(rec['A']), 'A': rec['A'],
                      'scaled_schur': 'scale' in rec}
                     for rec in grids['records']])

USAGE = ('usage: verify_phase5_general_m.py [-h]\n\n'
         'Replay every certificate under certs/ exactly and print the log that\n'
         'solvers/make_findings.py assembles the report from.  The command takes\n'
         'no input: the certificate set is pinned and every number is recomputed.\n')


def main(argv):
    # The replay is long and silent for a long time, so the one thing a caller
    # can reasonably ask for -- the usage -- is answered without running it.
    if argv:
        if argv[0] in ('-h', '--help'):
            sys.stdout.write(USAGE)
            return 0
        sys.stderr.write(USAGE)
        return 2
    manifest = load_exact_json(CERTS / 'manifest.json')
    for key in ('lean', 'external_audit'):
        require(manifest.get(key) == 'not_run', 'manifest %s metadata' % key)
    names = manifest['certificates']
    require(len(set(names)) == len(names), 'duplicate manifest entry')
    require(names == sorted(names), 'manifest not sorted')
    required = sorted(
        ['quartic_all_dim/q%d.json' % n for n in QUARTIC_ORDERS]
        + ['three_level_e66/L.json', 'three_level_e66/R.json',
           'three_level_e65/L.json', 'three_level_e65/R.json',
           'extensions/e65_n7_R.json', 'extensions/e65_n8_R.json',
           'extensions/e65_left_corner_n7.json',
           'extensions/e65_left_corner_n8.json',
           'extensions/fixed_grids.json'])
    require(names == required,
            'manifest certificate set differs from the required set '
            '(missing %r, unexpected %r)'
            % (sorted(set(required) - set(names)), sorted(set(names) - set(required))))
    # Every regular file below certs/ is a certificate, whatever its
    # extension; only the top-level manifest is exempt.  A stray .txt or a
    # nested sub/manifest.json is a file the manifest does not cover.
    on_disk = certificate_files()
    require(on_disk == required,
            'certs/ holds files outside the manifest certificate set: %r'
            % (sorted(set(on_disk) - set(required)),))
    preflight()

    groups = {}
    print('phase5_general_m exact Tier B replay: %d certificates' % len(names))
    for name in names:
        payload = load_exact_json(CERTS / name)
        kind = payload['kind']
        require(kind in VERIFIERS, 'unknown certificate kind %s' % kind)
        result = VERIFIERS[kind](payload)
        result['file'] = name
        groups.setdefault(kind, []).append(result)
        print(json.dumps(result, separators=(',', ':'), sort_keys=True))

    print('--- group summaries ---')
    quartic = groups.get('quartic_all_dim', [])
    identities = {}
    pivots = {}
    if quartic:
        degrees = [r['n'] for r in sorted(quartic, key=lambda r: r['n'])]
        require(tuple(degrees) == QUARTIC_ORDERS,
                'quartic degrees %r differ from 17..36' % (degrees,))
        require(all(r['total'] == 1 - r['n'] % 2 for r in quartic),
                'quartic denominator parity')
        frozen = [r for r in quartic if 17 <= r['n'] <= 32]
        later = [r for r in quartic if r['n'] > 32]
        rows = {'group': 'quartic_all_dim', 'degrees': degrees,
                'certificates': len(quartic),
                'positive_pivots': sum(r['positive_pivots'] for r in quartic),
                'target_monomials': sum(r['target_monomials'] for r in quartic),
                'transform_row_rank_total': sum(r['transform_row_rank_total'] for r in quartic),
                'square_transform_determinants_nonzero': sum(
                    r['square_transform_determinants_nonzero'] for r in quartic),
                'nonzero_residuals': sum(r['polynomial_residual_terms'] for r in quartic)}
        print(json.dumps(rows, separators=(',', ':'), sort_keys=True))
        identities['quartic_all_dim'] = rows['target_monomials']
        pivots['quartic_all_dim'] = rows['positive_pivots']
        gate = {'group': 'quartic_all_dim_frozen_17_32',
                'certificates': len(frozen),
                'positive_pivots': sum(r['positive_pivots'] for r in frozen),
                'target_monomials': sum(r['target_monomials'] for r in frozen)}
        print(json.dumps(gate, separators=(',', ':'), sort_keys=True))
        for key in ('certificates', 'positive_pivots', 'target_monomials'):
            require(gate[key] == ACCEPTANCE[('quartic_all_dim', key)],
                    'quartic acceptance gate %s' % key)
        if later:
            print(json.dumps({'group': 'quartic_all_dim_frontier_extension',
                              'degrees': [r['n'] for r in sorted(later, key=lambda r: r['n'])],
                              'certificates': len(later),
                              'positive_pivots': sum(r['positive_pivots'] for r in later),
                              'target_monomials': sum(r['target_monomials'] for r in later),
                              'nonzero_residuals': 0},
                             separators=(',', ':'), sort_keys=True))

    spectra = {}
    for result in groups.get('spectrum_interval', []):
        spectra.setdefault((result['m'], result['n']), []).append(result)
    require(set(spectra) == set(INTERVAL_SHIFTS),
            'unexpected spectrum groups %r' % (sorted(spectra),))
    for key in sorted(spectra):
        m, n = key
        certs = spectra[key]
        require(sorted(r['side'] for r in certs) == ['L', 'R'],
                'group %r must carry exactly one L and one R certificate' % (key,))
        records = [rec for r in certs for rec in r['records']]
        require(len(records) == len({(rec['k'], rec['side'], rec['variant'], rec['L'],
                                      rec['low'], rec['j'], rec['b'], rec['lam'])
                                     for rec in records}),
                'repeated block in group %r' % (key,))
        shifts = sorted({rec['k'] for rec in records})
        require(shifts == list(INTERVAL_SHIFTS[key]),
                'shift set %r of group %r is incomplete' % (shifts, key))
        coverage = coverage_by_shift(records)
        require(sorted(coverage) == list(INTERVAL_SHIFTS[key]),
                'coverage missing a shift in group %r' % (key,))
        summary = {'group': 'spectrum_interval', 'm': m, 'n': n,
                   'certificates': len(certs),
                   'records': len(records),
                   'positive_pivots': sum(r['totals']['positive_pivots'] for r in certs),
                   'word_evaluations': sum(r['totals']['word_evaluations'] for r in certs),
                   'gram_blocks': sum(r['totals']['gram_blocks'] for r in certs),
                   'nonzero_residuals': 0}
        if key in CLOSED_SPECTRA:
            for k, merged in sorted(coverage.items()):
                require(merged == [['0', '1']],
                        'shift %d of %r is not covered on all of [0, 1]: %r'
                        % (k, key, merged))
            # Merged coverage is necessary but not sufficient: intervals from
            # different Pólya families describe different polynomials.  Each
            # closed half-interval needs one common (b, lam) family that
            # certifies every required top shift j = 2 .. n + 2b.
            closures = closing_families(records, n)
            require(all(F(rec['L']) == 2 for rec in records),
                    'closed spectrum %r needs the half-intervals at L = 2' % (key,))
            require(all(rec['covers'] in (['0', '1/2'], ['1/2', '1']) for rec in records),
                    'half intervals do not meet cleanly at rho = 1/2 in %r' % (key,))
            # boundary continuity: at the meeting point rho = 1/2 both
            # parametrisations must present the same multiset of levels, so the
            # shift target -- a symmetric function of the levels -- agrees there.
            for k in INTERVAL_SHIFTS[key]:
                pair = [rec for rec in records if rec['k'] == k]
                # a shift may carry several blocks per side (different Pólya
                # multipliers all proving the same identity); what the meeting
                # point needs is that each side is represented.
                require({rec['side'] for rec in pair} == {'L', 'R'},
                        'shift %d of %r is missing a side' % (k, key))
                limits = []
                for side in ('L', 'R'):
                    rec = next(item for item in pair if item['side'] == side)
                    L = F(rec['L'])
                    if side == 'L':
                        g = (F(0), 1 / L, F(1))
                    else:
                        g = (F(1), 1 - 1 / L, F(0))
                    limits.append(tuple(sorted(g)))
                require(limits[0] == limits[1],
                        'the half intervals disagree at the meeting point of '
                        'shift %d in %r: %r vs %r'
                        % (k, key, limits[0], limits[1]))
            summary.update({'coverage': {str(k): v for k, v in sorted(coverage.items())},
                            'closed': True,
                            'closed_by_polya_family': closures})
        else:
            require(len(records) == EXTENSION_RECORDS[n],
                    'extension group n = %d has %d records, expected %d'
                    % (n, len(records), EXTENSION_RECORDS[n]))
            # The two coverage tables are pinned and reported apart: a record
            # whose target is the single term [k, 0, 1] states W_k >= 0 on its
            # interval, and a record with a longer expansion states a positive
            # multiplier combination such as W_4 + t W_2 >= 0 and nothing about
            # any one shift.  Merging them by k would report standalone coverage
            # on the left corner for k >= 4 that no certificate states.
            single = single_shift_coverage(records, n)
            combinations = multiplier_combination_coverage(records, n)
            require(single == EXTENSION_SINGLE_SHIFT_COVERAGE[n],
                    'single-shift coverage of n = %d differs from the pinned '
                    'table: %r' % (n, single))
            require(combinations == EXTENSION_MULTIPLIER_COMBINATION_COVERAGE[n],
                    'multiplier-combination coverage of n = %d differs from the '
                    'pinned table: %r' % (n, combinations))
            covered = sorted(set(single) | {item['k'] for item in combinations})
            require(covered == list(INTERVAL_SHIFTS[(m, n)]),
                    'the extension group n = %d says nothing about the shifts '
                    '%r' % (n, sorted(set(INTERVAL_SHIFTS[(m, n)]) - set(covered))))
            summary.update({'single_shift_coverage':
                                {str(k): v for k, v in single.items()},
                            'multiplier_combination_coverage': combinations,
                            'closed': False,
                            'left_corner_families': left_corner_families(
                                [rec for rec in records if rec['side'] == 'L'], n)})
            require(summary['left_corner_families'] == LEFT_CORNER_FAMILIES[n],
                    'left-corner family coverage of n = %d differs from the '
                    'pinned table' % n)
        print(json.dumps(summary, separators=(',', ':'), sort_keys=True))
        identities['spectrum_%d_%d' % (m, n)] = summary['word_evaluations']
        pivots['spectrum_%d_%d' % (m, n)] = summary['positive_pivots']
        if key in CLOSED_SPECTRA:
            for gate_key, field in (('positive_pivots', 'positive_pivots'),
                                    ('word_evaluations', 'word_evaluations')):
                require(summary[field] == ACCEPTANCE[('spectrum_interval',
                                                      '%d,%d' % (m, n), gate_key)],
                        'spectrum acceptance gate %d,%d/%s' % (m, n, gate_key))

    fixed = groups.get('fixed_spectrum_grid', [])
    if fixed:
        require(len(fixed) == 1, 'expected a single fixed-spectrum certificate')
        records = fixed[0]['records']
        require(len(records) == 17, 'fixed-spectrum record count')
        fixed_grid_keys(records)
        summary = {'group': 'fixed_spectrum_grid',
                   'certificates': len(fixed),
                   'records': sum(len(r['records']) for r in fixed),
                   'positive_pivots': sum(r['totals']['positive_pivots'] for r in fixed),
                   'words': sum(r['totals']['words'] for r in fixed),
                   'nonzero_residuals': 0}
        print(json.dumps(summary, separators=(',', ':'), sort_keys=True))
        identities['fixed_spectrum_grid'] = summary['words']
        pivots['fixed_spectrum_grid'] = summary['positive_pivots']

    require(sorted(identities) == ['fixed_spectrum_grid', 'quartic_all_dim',
                                   'spectrum_5_6', 'spectrum_5_7', 'spectrum_5_8',
                                   'spectrum_6_6'],
            'identity groups %r' % (sorted(identities),))
    print(json.dumps({'group': 'all', 'certificates': sum(len(v) for v in groups.values()),
                      'identities_itemized': identities,
                      'identities_total': sum(identities.values()),
                      'positive_pivots_itemized': pivots,
                      'positive_pivots': sum(pivots.values()),
                      'nonzero_residuals': 0},
                     separators=(',', ':'), sort_keys=True))
    print('RESULT: PASS')
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv[1:]))
    except VerificationError as error:
        print('RESULT: FAIL %s' % error)
        sys.exit(1)
