#!/usr/bin/env python3
"""OPTIONAL historical extraction utility: copy exact Tier B payloads out of
the read-only Phase 5 design probes into self-contained certificate files under
../certs/.

The certificates this script produced are already committed under ``certs/`` and
the standalone verifier replays them without the probes directory, so nothing
here is needed to check the archive.  The script is kept for provenance only,
and the probes directory is an optional input: on a clean checkout it may be
absent, in which case the script says so and exits instead of failing on a
missing file.  The probes directory is read-only for Track 5A; this script never
writes there.  Every emitted certificate carries its own metadata so that
``verify_phase5_general_m.py`` can replay it without any generator code.

Run:  python3 -B solvers/extract_probe_certs.py [--probe-dir DIR]
"""
import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent                      # .../phase5_general_m
DEFAULT_PROBE = ROOT.parent / 'phase5_design' / 'probes_5a'
CERTS = ROOT / 'certs'

PROBE = None                            # set from --probe-dir in main()


def load(name):
    with open(PROBE / name) as handle:
        return json.load(handle)


def jsonl(name):
    with open(PROBE / name) as handle:
        return [json.loads(line) for line in handle if line.strip()]


def write(path, payload):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, separators=(',', ':'), sort_keys=True) + '\n')
    return path


def grams_of(record):
    return json.loads((PROBE / record['file']).read_text())


def spectrum_record(rec, m, n):
    out = {'m': m, 'n': n, 'k': rec['k'], 'side': rec['side'],
           'L': str(rec['L']), 'variant': rec['variant'], 'extra': rec['extra']}
    if 'low' in rec:
        out['low'] = rec['low']
    if 'terms' in rec:
        out['terms'] = rec['terms']
    if 'j' in rec:
        out['j'] = rec['j']
    if 'b' in rec:
        out['b'] = rec['b']
        out['lam'] = str(rec['lam'])
    out['file'] = rec['file']
    out['grams'] = grams_of(rec)
    return out


def quartic():
    index = []
    for n in range(17, 37):
        total = 1 - n % 2
        if n <= 32:
            src = load('all_%d_%d_0.json' % (n, total))
        else:
            # degrees above the frozen probe range come from the frontier
            # driver (solvers/quartic_push_reduced.py), not from the design
            # probes; the certificate set is declared here, never inferred
            # from whatever happens to sit in the tree.
            src = json.loads((HERE / 'raw' / ('all_%d_%d_0.json'
                                              % (n, total))).read_text())
        payload = {'kind': 'quartic_all_dim', 'n': n, 'total': total,
                   'local': 0, 'root': 1,
                   'transform': src['transform'], 'grams': src['grams']}
        rel = 'quartic_all_dim/q%d.json' % n
        write(CERTS / rel, payload)
        index.append(rel)
    return index


def four_six_six():
    index = []
    for side in ('L', 'R'):
        rows = jsonl('cover_%s.jsonl' % side)
        assert sorted(r['k'] for r in rows) == list(range(2, 7)), side
        payload = {'kind': 'spectrum_interval', 'm': 6, 'n': 6, 'side': side,
                   'records': [spectrum_record(r, 6, 6) for r in rows]}
        rel = 'three_level_e66/%s.json' % side
        write(CERTS / rel, payload)
        index.append(rel)
    return index


def four_six_five():
    index = []
    left = jsonl('paired_6.jsonl')
    assert sorted(r['j'] for r in left) == list(range(2, 9)), 'Pólya shift range'
    right = [r for r in jsonl('quintic_6.jsonl') if r['side'] == 'R']
    assert sorted(r['k'] for r in right) == list(range(2, 7)), 'right range'
    for side, rows, rel in (('L', left, 'three_level_e65/L.json'),
                            ('R', right, 'three_level_e65/R.json')):
        payload = {'kind': 'spectrum_interval', 'm': 5, 'n': 6, 'side': side,
                   'records': [spectrum_record(r, 5, 6) for r in rows]}
        write(CERTS / rel, payload)
        index.append(rel)
    return index


def extensions():
    index = []
    for n in (7, 8):
        rows = [r for r in jsonl('right_%d.jsonl' % n) if 'exact' in r]
        payload = {'kind': 'spectrum_interval', 'm': 5, 'n': n, 'side': 'R',
                   'records': [spectrum_record(r, 5, n) for r in rows]}
        rel = 'extensions/e65_n%d_R.json' % n
        write(CERTS / rel, payload)
        index.append(rel)
    return index


def fixed_grids():
    """Seventeen fixed multi-spectrum grid certificates (reference archive)."""
    index = []
    groups = [('fixed_even.jsonl', 'even'), ('fixed_odd.jsonl', 'odd'),
              ('cauchy.jsonl', 'schur')]
    payloads = []
    for name, tag in groups:
        for rec in jsonl(name):
            if 'exact' not in rec:
                continue
            # a fixed m-level grid records the (E_{m,m}) inequality, so both the
            # degree n and the shift k of such a record are m (not 6).
            levels = rec.get('m', 6)
            item = {'m': levels, 'A': rec['A'], 'n': levels,
                    'side': 'fixed', 'k': levels, 'L': '2', 'variant': 0,
                    'faithful': False, 'grid': tag,
                    'file': rec['exact']['file'],
                    'grams': json.loads((PROBE / rec['exact']['file']).read_text())}
            if 'scale' in rec:
                item['scale'] = rec['scale']
            payloads.append(item)
    payload = {'kind': 'fixed_spectrum_grid', 'records': payloads}
    rel = 'extensions/fixed_grids.json'
    write(CERTS / rel, payload)
    index.append(rel)
    return index


def main(argv=()):
    global PROBE
    parser = argparse.ArgumentParser(
        description='Optional historical extraction of the committed Tier B '
                    'certificates from the Phase 5 design probes.')
    parser.add_argument('--probe-dir', metavar='DIR', default=str(DEFAULT_PROBE),
                        help='the Phase 5 probe directory to read '
                             '(default: %(default)s); it is an optional input, '
                             'and the extracted certificates are already '
                             'committed under certs/')
    args = parser.parse_args(list(argv))
    PROBE = Path(args.probe_dir)
    if not PROBE.is_dir():
        sys.exit('extract_probe_certs: the optional probe directory %s is not '
                 'present.\nThis utility only re-extracts certificates that are '
                 'already committed under\ncerts/ and replayed by '
                 'verify_phase5_general_m.py; name a probe directory with\n'
                 '--probe-dir if you have one.' % (PROBE,))
    index = []
    for fn in (quartic, four_six_six, four_six_five, extensions, fixed_grids):
        index.extend(fn())
    write(CERTS / 'manifest.json',
          {'certificates': sorted(index),
           'phase': '5A',
           'scope': 'phase5_general_m (Track 5 WP-5A): exact Tier B certificates '
                    'replayed by verify_phase5_general_m.py',
           'lean': 'not_run',
           'external_audit': 'not_run'})
    print(json.dumps({'certificates': len(index), 'files': index}, indent=2))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
