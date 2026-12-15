#!/usr/bin/env python3
"""WP-5A2 route A: push the all-dimension arbitrary-Hermitian-B quartic
frontier (E_{n,4}) beyond n = 32.

The search reuses the dominant-anchor geometric-series facial reduction of the
Phase-5 probes (``universal.solve_order``): the exposer family
``c[d-j-k, j, k] = c[d-j-k+1, j, k-1]`` cuts the degenerate zero space that made
the free monomial SDP ill conditioned from n = 19 on.  Numerical iterates are
accepted only through the exact rational rationalisation of
``affine.round_exact``; the payload is then re-checked by the standalone
verifier, so a numerically "almost solved" run is harmless here.

Usage:  python3 -B solvers/quartic_push.py 33 34 35
Writes: solvers/raw/all_<n>_<total>_0.json  (raw probe layout)

The numerical stack this driver calls is optional and is not part of this
directory: the payloads it produced are committed under ``solvers/raw/``, the
certificates extracted from them under ``certs/``, and
``verify_phase5_general_m.py`` replays those with the standard library alone.
A run without the stack exits with one message naming what is missing; a
checkout that carries it can be pointed at with ``--solver-dir``.
"""
import argparse
import json
import os
import sys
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

DRIVER = 'quartic_push'


def solve_order():
    """The probe stack's ``universal.solve_order``, or one clear exit."""
    return probe_stack.require(DRIVER, 'universal').solve_order


def run(n, solver):
    total = 1 - n % 2
    record = {'n': n, 'total': total, 'local': 0, 'route': 'dominant_anchor_facial_reduction'}
    try:
        result = solver(n, total, 0)
    except Exception as error:                                   # solver failure
        record.update(status=type(error).__name__, detail=str(error)[:200])
        return record
    exact = result.get('exact')
    if exact:
        record.update(status='exact', file='all_%d_%d_0.json' % (n, total),
                      positive_pivots=exact['positive_pivots'],
                      min_pivot=exact['min_pivot'])
    else:
        history = result.get('history') or []
        record.update(status='no_exact_rational_point',
                      last=history[-1] if history else None,
                      iterations=len(history))
    return record


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('degrees', nargs='*', type=int, default=[],
                        help='quartic degrees to push (default 33)')
    parser.add_argument('--solver-dir', action='append', default=[],
                        metavar='DIR',
                        help='directory carrying the optional numerical stack; '
                             'may be repeated')
    args = parser.parse_args(argv)
    probe_stack.add_paths(args.solver_dir)
    solver = solve_order()
    RAW.mkdir(exist_ok=True)
    os.chdir(RAW)
    degrees = args.degrees or [33]
    out = []
    for n in degrees:
        record = run(n, solver)
        print(json.dumps(record, default=str, sort_keys=True), flush=True)
        out.append(record)
    (HERE / 'quartic_push_results.json').write_text(
        json.dumps(out, indent=2, sort_keys=True, default=str) + '\n')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
