#!/usr/bin/env python3
"""WP-5A2 route A (second driver): push the all-dimension quartic frontier with
the dominant-anchor geometric-series reduced basis of ``high_degree``.

``high_degree.reduced`` imposes the vanishing-jet recurrences
``c[d-j-k, j, k] = c[d-j-k+1, j, k-1]`` at one dominant anchor before the SDP,
which is what made n = 19 ... 32 recoverable.  Several jet depths (``tweak``)
are tried in turn; the first one whose exact rationalisation passes the local
``round_exact`` gate is written as ``solvers/raw/all_<n>_<total>_0.json`` and is
re-verified independently afterwards.

Usage:  python3 -B solvers/quartic_push_reduced.py 33 34 35 36

``high_degree`` is part of the optional numerical search stack and is not part
of this directory, so the import is deferred to a run and its absence becomes
one message instead of a ``ModuleNotFoundError`` at load time.  The payloads
this driver produced are committed under ``solvers/raw/`` and the certificates
extracted from them under ``certs/``; ``verify_phase5_general_m.py`` replays
those without the stack.  ``--solver-dir`` names a checkout that carries it.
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

DRIVER = 'quartic_push_reduced'


def reduced_go():
    """The probe stack's ``high_degree.go``, or one clear exit."""
    return probe_stack.require(DRIVER, 'high_degree').go


def run(n, go, tweaks=(0, 1, 2, 3, 4, 5)):
    total = 1 - n % 2
    record = {'n': n, 'total': total, 'route': 'reduced_basis_geometric_series'}
    tried = []
    for tweak in tweaks:
        try:
            info = go(n, 0, tweak)
        except Exception as error:                               # solver failure
            tried.append({'tweak': tweak, 'status': type(error).__name__,
                          'detail': str(error)[:160]})
            continue
        tried.append({'tweak': tweak, 'status': info.get('status', 'ran'),
                      'min_eig': info.get('min_eig'),
                      'max_scaled': info.get('max_scaled'),
                      'exact': 'exact' in info})
        if 'exact' in info:
            record.update(status='exact', tweak=tweak,
                          file='all_%d_%d_0.json' % (n, total),
                          positive_pivots=info['exact']['positive_pivots'],
                          min_pivot=info['exact']['min_pivot'],
                          tries=tried)
            return record
    record.update(status='no_exact_rational_point', tries=tried)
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
    go = reduced_go()
    RAW.mkdir(exist_ok=True)
    os.chdir(RAW)
    degrees = args.degrees or [33]
    out = []
    for n in degrees:
        record = run(n, go)
        print(json.dumps(record, default=str, sort_keys=True), flush=True)
        out.append(record)
        (HERE / 'quartic_push_reduced_results.json').write_text(
            json.dumps(out, indent=2, sort_keys=True, default=str) + '\n')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
