#!/usr/bin/env python3
"""Adopt left-corner quintic blocks only if the standalone verifier accepts them.

The search driver reports a block as ``exact`` when ``affine.round_exact``
reproduces every SDP row in exact rational arithmetic.  That is a statement
about the *search* encoding; a certificate is only admissible if the
independent replay of ``verify_phase5_general_m.py`` (which rebuilds the
projected path basis from ``spectrum_basis``) reproduces the same identity.
This script performs that gate, writes the surviving blocks to
``certs/extensions/`` and reports which shift degrees remain open.

Blocks are grouped by the *complete* multiplier key ``(n, b, lam, j)``: the
Pólya multiplier ``(s^2 + lam t)^b`` depends on both ``lam`` and ``b``, so a
group keyed only by ``(n, j)`` mixes different targets and hides collisions.
The required shift set of a family with exponent ``b`` is
``2 <= j <= n + 2b`` (the exponent ``b`` multiplier splits the top shift into
``j, j-2, ..., j-2b``), which is ``n + 2`` for ``b = 1`` but ``n + 4`` for
``b = 2``.
"""
import argparse
import importlib.util
import json
import os
import sys
from pathlib import Path

os.environ['PYTHONDONTWRITEBYTECODE'] = '1'

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CERTS = ROOT / 'certs'
RAW = HERE / 'raw'


def load_verifier():
    """Load the standalone verifier only when a real adoption run needs it."""
    spec = importlib.util.spec_from_file_location(
        'verifier', str(ROOT / 'verify_phase5_general_m.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def candidate(record):
    return {'kind': 'spectrum_interval', 'm': 5, 'n': record['n'],
            'side': 'L',
            'records': [{'m': 5, 'n': record['n'], 'k': record['k'],
                         'side': 'L', 'L': record['L'],
                         'variant': record['variant'], 'extra': 0,
                         'low': record['low'], 'j': record['j'],
                         'b': record['b'], 'lam': str(record['lam']),
                         'terms': record['terms'],
                         'file': record['file'],
                         'grams': json.loads((RAW / record['file']).read_text())}]}


def main(argv=None):
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__.splitlines()[0])
    parser.add_argument('--apply', action='store_true',
                        help='gate the left-corner blocks and write '
                             'certs/extensions/, left_corner_adoption.json '
                             'and certs/manifest.json; without this flag the '
                             'script writes nothing')
    args = parser.parse_args(argv)
    if not args.apply:
        print('adopt_left_corner: dry run (no --apply): certs/, '
              'certs/manifest.json and left_corner_adoption.json are '
              'untouched; rerun with --apply to gate and adopt the blocks')
        return 0
    return adopt()


def adopt():
    verifier = load_verifier()
    results = json.loads((HERE / 'quintic_left_corner_results.json').read_text())
    accepted = {}
    rejected = []
    missing = []
    for record in results:
        if record.get('status') != 'exact':
            continue
        raw_file = RAW / record['file']
        if not raw_file.exists():
            missing.append({'n': record['n'], 'j': record['j'], 'b': record['b'],
                            'lam': str(record['lam']),
                            'file': record['file']})
            continue
        payload = candidate(record)
        try:
            verifier.verify_interval(payload)
        except Exception as error:
            rejected.append({'n': record['n'], 'j': record['j'], 'b': record['b'],
                             'lam': str(record['lam']), 'k': record['k'],
                             'low': record['low'], 'variant': record['variant'],
                             'reason': str(error)[:160]})
            continue
        key = (record['n'], record['b'], str(record['lam']))
        group = accepted.setdefault(key, {})
        group.setdefault(record['j'], (record, payload['records'][0]))

    summary = {}
    for n in (7, 8):
        for b in (1, 2):
            for lam in ('1', '2'):
                group = accepted.get((n, b, lam), {})
                required = list(range(2, n + 2 * b + 1))
                have = sorted(group)
                summary['%d/%d/%s' % (n, b, lam)] = {
                    'n': n, 'b': b, 'lam': lam,
                    'required_shifts': required,
                    'required_max_shift': n + 2 * b,
                    'verified_shifts': have,
                    'open_shifts': [j for j in required if j not in have]}

    for n in (7, 8):
        records = []
        for b in (1, 2):
            for lam in ('1', '2'):
                group = accepted.get((n, b, lam), {})
                records.extend(record for _, record in
                               (group[j] for j in sorted(group)))
        payload = {'kind': 'spectrum_interval', 'm': 5, 'n': n, 'side': 'L',
                   'records': records,
                   'coverage': {key: value for key, value in summary.items()
                                if value['n'] == n}}
        path = CERTS / 'extensions' / ('e65_left_corner_n%d.json' % n)
        path.write_text(json.dumps(payload, separators=(',', ':'),
                                   sort_keys=True) + '\n')

    (HERE / 'left_corner_adoption.json').write_text(
        json.dumps({'summary': summary, 'rejected': rejected,
                    'missing_raw_files': missing,
                    'grouping': '(n, b, lam, j); a block survives only if the '
                                'independent replay of verify_phase5_general_m.py '
                                'reproduces every shift identity',
                    'lean': 'not_run', 'external_audit': 'not_run'},
                   indent=2, sort_keys=True) + '\n')

    # declare the two left-corner certificates in the manifest by name; the
    # manifest is a fixed list, never a directory scan.
    manifest_path = CERTS / 'manifest.json'
    manifest = json.loads(manifest_path.read_text())
    names = [name for name in manifest['certificates']
             if not name.startswith('extensions/e65_left_corner')]
    names += ['extensions/e65_left_corner_n%d.json' % n for n in (7, 8)]
    manifest['certificates'] = sorted(names)
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + '\n')

    print(json.dumps(summary, indent=2, sort_keys=True))
    print('rejected by the independent replay: %d' % len(rejected))
    for item in rejected[:8]:
        print(item)
    print('raw files missing: %d' % len(missing))
    return 0


if __name__ == '__main__':
    sys.exit(main())
