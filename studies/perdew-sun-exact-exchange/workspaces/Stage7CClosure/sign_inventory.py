"""Read the compact sign coverage from the checked-in masks and outer cuts.

The counts overlap the older 17 frozen-panel leaves. Each original cell
is counted once. Sign coverage does not imply the stronger LeafBound.
"""
import argparse
from collections import Counter
from pathlib import Path
import re

from adaptive_inventory import export

HERE = Path(__file__).resolve().parent


def inventory(output):
    export(output)
    completed = {int(v) for v in re.findall(
        r'Signed\.signed(\d+)', (HERE/'SignBatches.lean').read_text().split('private theorem')[0])}
    regions = ''.join(p.read_text() for p in sorted(HERE.glob('SignExterior[0-9]*.lean')))
    cuts = {int(i): int(c) for i,c in re.findall(r'Region := ⟨Signed\.signed(\d+), (\d+),', regions)}
    local = {}
    for i in map(int, re.findall(r'some batch(\d+)', regions)):
        text = (HERE/f'SignBatch{i:03}.lean').read_text()
        local[i] = int(re.search(r'⟨table\d+, \d+, \d+, (0x[0-9a-f]+)', text)[1], 0)
    claims = (HERE/'PhaseClaims.lean').read_text().split('private theorem')[0]
    panels = {(int(i), int(j)) for i,j in re.findall(r'Band(\d+)\.target Band\1\.cell(\d+)', claims)}
    panels.update((int(i), 0) for i in re.findall(r'Envelope\.first(\d+)', claims))
    rows = (output/'remaining_7c8.tsv').read_text().splitlines()
    counts = Counter()
    with (output/'remaining_sign_7c11.tsv').open('w') as out:
        print(rows[0], file=out)
        for line in rows[1:]:
            i,j,_,_,lo,*_ = map(int, line.split())
            if (i,j) in panels:
                counts[i,'panel'] += 1
            elif i in completed or (local.get(i, 0) >> (144*j)) % 2**144:
                counts[i,'chain'] += 1
            elif lo >= cuts[i]:
                counts[i,'exterior'] += 1
            else:
                counts[i,'remaining'] += 1
                print(line, file=out)
    totals = Counter()
    with (output/'bands_sign_7c11.tsv').open('w') as out:
        print('band', 'cells', 'through_7c8', 'panel', 'chain', 'exterior',
              'nonpositive', 'remaining', sep='\t', file=out)
        for row in (output/'bands_7c8.tsv').read_text().splitlines()[1:]:
            i,n,_,_,old,_ = map(int, row.split())
            panel, chain, exterior, remaining = (counts[i,k] for k in
                                                  ('panel','chain','exterior','remaining'))
            print(i, n, old, panel, chain, exterior, n-remaining, remaining, sep='\t', file=out)
            totals.update(bands=1, complete=int(remaining == 0), cells=n, through_7c8=old,
                          panel=panel, chain=chain, exterior=exterior,
                          nonpositive=n-remaining, remaining=remaining)
    print(' '.join(f'{k}={v}' for k,v in totals.items()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, nargs='?', default=Path('build/sign'))
    inventory(parser.parse_args().output)
