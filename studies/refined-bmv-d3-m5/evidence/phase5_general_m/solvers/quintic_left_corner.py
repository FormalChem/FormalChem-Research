#!/usr/bin/env python3
"""WP-5A3: close the remaining left corner of the 3-spectrum quintic
(E_{n,5}) for n = 7, 8.

WP-5A1 archives the right blocks of (E_{7,5}) and (E_{8,5}): with the
reflected coordinate ``g = (1, 1-t, 0)`` and

    t = w^2 / (L (1 + w^2))  in  [0, 1/L),

a block with length ``L`` covers ``rho = 1 - t`` in ``(1 - 1/L, 1]``, so the
uniform right interval covered by *every* archived block is ``[1/8, 1]`` for
``n = 7`` (blocks with L = 16/15 and 8/7) and ``[1/4, 1]`` for ``n = 8``
(blocks with L = 16/15, 8/7 and 4/3).  What is still open is the corner
``rho in [0, 1/16]``.

This driver attacks exactly that corner on the *left* coordinate
``g = (0, t, 1)`` with ``L = 16`` (hence the same sweep ``t in [0, 1/16)``),
reusing the Pólya multiplier ``(s^2 + lam*t)^b`` that closed the (E_{6,5}) left
half, and the coalescing-spectrum projected path basis of ``tails.model``.
Only exact rational reconstructions are reported as certificates; anything
below is a numerical search (never a proof of the inequality).

The shift range of the search is ``2 <= j <= n + 2b`` for multiplier exponent
``b``: a ``b``-fold multiplier splits the top shift ``j`` into the ``b + 1``
shifts ``j - 2h``, so the family of exponent ``b`` has to be run out to
``j = n + 2b`` before its shift set is complete.

Usage:  python3 -B solvers/quintic_left_corner.py

``quintic.model`` and ``affine.margin``/``affine.round_exact`` come from the
optional numerical search stack, which is not part of this directory, so the
imports are deferred to a run and their absence becomes one message instead of
a ``ModuleNotFoundError`` at load time.  The blocks this driver found are
committed as ``certs/extensions/e65_left_corner_n{7,8}.json``; the standalone
verifier replays them without the stack.  ``--solver-dir`` names a checkout
that carries it.
"""
import argparse
import json
import os
import sys
from fractions import Fraction as Fr
from math import comb
from pathlib import Path

for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
            'RAYON_NUM_THREADS'):
    os.environ.setdefault(key, '1')
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'

HERE = Path(__file__).resolve().parent
RAW = HERE / 'raw'
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import probe_stack                                             # noqa: E402

DRIVER = 'quintic_left_corner'


def stack():
    """The probe stack's ``quintic`` and ``affine`` modules, or one clear exit."""
    return (probe_stack.require(DRIVER, 'quintic'),
            probe_stack.require(DRIVER, 'affine'))


def polya_block(n, j, b, lam, variant, L, quintic, affine, save=True):
    """One Pólya-weighted left block for shift j with multiplier (s^2+lam t)^b."""
    terms = [(j - 2 * h, h, comb(b, h) * lam ** h) for h in range(b + 1)
             if 2 <= j - 2 * h <= n]
    origin = min(h for _, h, _ in terms)
    terms = [(i, h - origin, x) for i, h, x in terms]
    low = min(i + h for i, h, x in terms)
    top = max(i + h for i, h, x in terms)
    coeff, model = quintic.coeff, quintic.model
    margin, round_exact = affine.margin, affine.round_exact

    def rhs(k, side, w):
        return [sum(x * coeff(n, i, side, tuple(sorted(w)))[r - h]
                    for i, h, x in terms if 0 <= r - h <= i)
                for r in range(k + 1)]

    record = {'n': n, 'j': j, 'k': top, 'low': low, 'side': 'L', 'L': str(L),
              'b': b, 'lam': lam, 'variant': variant, 'corner': '[0, 1/%d]' % L,
              'terms': [list(t) for t in terms]}
    rows, target, blocks, scale, groups = model(top, 'L', L, 0, variant, 5, rhs, low)
    try:
        info, point, _ = margin(rows, target, blocks, scale)
    except Exception as error:                                  # solver failure
        record.update(status=type(error).__name__)
        return record
    record.update({key: info[key] for key in ('status', 'min_eig', 'max_scaled')
                   if key in info})
    if point is not None and info['min_eig'] > 1e-7 and info['max_scaled'] < 1e-7:
        solution = round_exact(rows, target, blocks, point,
                               None if variant else groups)
        if solution:
            # the multiplier parameters (b, lam) belong in the name: without
            # lam two different multipliers wrote the same file and the second
            # one silently overwrote (and then failed to replay) the first.
            name = 'left_%d_%d_%d_%d_%s_%d.json' % (n, j, b, lam, L, variant)
            Path(name).write_text(json.dumps(solution['grams'],
                                             separators=(',', ':')) + '\n')
            record.update(status='exact', file=name,
                          positive_pivots=solution['positive_pivots'],
                          min_pivot=solution['min_pivot'])
    return record


def main(argv=()):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--solver-dir', action='append', default=[],
                        metavar='DIR',
                        help='directory carrying the optional numerical stack; '
                             'may be repeated')
    args = parser.parse_args(list(argv))
    probe_stack.add_paths(args.solver_dir)
    quintic, affine = stack()
    RAW.mkdir(exist_ok=True)
    os.chdir(RAW)
    results = []
    for n in (7, 8):
        for b in (1, 2):
            # exponent b splits the top shift j into j, j-2, ..., j-2b, so the
            # required shift set of the family is 2 <= j <= n + 2b.
            for j in range(2, n + 2 * b + 1):
                for lam in (1, 2):
                    for variant in (0, 9, 10, 24, 31):
                        result = polya_block(n, j, b, lam, variant, 16,
                                             quintic, affine)
                        results.append(result)
                        print(json.dumps({k: v for k, v in result.items()
                                          if k != 'terms'}, default=str,
                                         sort_keys=True), flush=True)
                        if result.get('status') == 'exact':
                            break
    (HERE / 'quintic_left_corner_results.json').write_text(
        json.dumps(results, indent=2, sort_keys=True, default=str) + '\n')
    exact = [r for r in results if r.get('status') == 'exact']
    print(json.dumps({'attempts': len(results), 'exact': len(exact),
                      'closed': [(r['n'], r['j']) for r in exact]}, sort_keys=True))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
