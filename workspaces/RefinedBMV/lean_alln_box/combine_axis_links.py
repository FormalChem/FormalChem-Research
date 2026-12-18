"""Amortize the analytic q-axis import across adjacent verified source labels."""
from pathlib import Path
from bundle_tile_rows import combine
from emit_tile_stages import SRC

def combine_labels(tile,n,first,stop):
    t=tile.replace('BoxMargins','BoxTile')
    head=t+'Axis'+n+'QPart';parts=[head+str(i) for i in range(first,stop)]
    group=head+str(first)+'To'+str(stop-1)
    if (SRC/(group+'.lean')).is_file():return group
    paths=[SRC/(m+'.lean') for m in parts]
    if any(not p.is_file() for p in paths):raise FileNotFoundError(parts)
    if any((SRC/'.olean_box'/(m+'.olean')).exists() for m in parts):
        raise ValueError('retain previously checked individual labels')
    combine(group,parts)
    originals=SRC/'.olean_box'/'individual-q-axis-imports';originals.mkdir(exist_ok=True)
    adapters=SRC/'.olean_box'/'individual-q-axis-proofs';adapters.mkdir(exist_ok=True)
    consumers=[]
    for p in SRC.glob('*.lean'):
        if p.stem==group:continue
        with p.open() as f:
            imports=[]
            for l in f:
                if l.startswith('namespace '):break
                if l.startswith('import '):imports.append(l.split()[1])
        affected=[v for v in imports if v in parts]
        if not affected:continue
        before=p.read_text()
        saved=originals/p.name
        if not saved.is_file():saved.write_text(before)
        new=before.replace('import '+affected[0]+'\n','import '+group+'\n')
        for v in affected[1:]:new=new.replace('import '+v+'\n','')
        p.write_text(new);consumers.append(p.stem)
    if not consumers:raise ValueError('no user of q-axis proof bundle '+group)
    for p in paths:p.rename(adapters/p.name)
    return group

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('factor');p.add_argument('first',type=int);p.add_argument('stop',type=int)
    a=p.parse_args();print(combine_labels(a.tile,a.factor,a.first,a.stop))
