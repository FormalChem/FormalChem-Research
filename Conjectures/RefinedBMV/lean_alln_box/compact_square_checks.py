"""Check square rows in their defining literal modules and share their arithmetic soundness proofs."""
from shutil import copy2
import re
from collections import defaultdict
from emit_tile_stages import SRC
from bundle_tile_rows import combine
from split_numeric_row import input_parts

def wrapper_consumers():
    result=defaultdict(set)
    for f in SRC.glob('*.lean'):
        with f.open() as h:
            for line in h:
                if line.startswith('namespace '):
                    break
                if line.startswith('import ') and re.search(r'SquarePieces\d+$',line.strip()):
                    result[line.split()[1]].add(f.stem)
    return result


def residue_consumers():
    result=defaultdict(set)
    for path in SRC.glob('*.lean'):
        with path.open() as stream:
            for line in stream:
                if line.startswith('namespace '):break
                if line.startswith('import '):
                    dep=line.split()[1]
                    if re.search(r'SquarePieces\d+At\d+$',dep):result[dep].add(path.stem)
    return result


def group_square_numbers(root,consumers,protected=()):
    """Keep the bounded kernel calculations for one square coefficient in separate declarations."""
    from emit_tile_stages import write_text_if_changed
    close=root+'Finish';obj=SRC/'.olean_box'
    parts=sorted((p.stem for p in SRC.glob(root+'At*.lean')),
                 key=lambda n:int(n.rsplit('At',1)[1]))
    if not parts or not (SRC/(close+'.lean')).is_file():return 0
    names=set(parts)|{close}
    archive=obj/'grouped-square-numbers';target=SRC/(close+'.lean');saved_close=archive/target.name
    if names.intersection(protected) or any((obj/(n+'.olean')).exists() for n in parts):return 0
    if (obj/(close+'.olean')).exists() and not saved_close.is_file():return 0
    if any(consumers[n]-names for n in parts):return 0
    archive.mkdir(exist_ok=True)
    if saved_close.is_file() and saved_close.read_bytes()!=target.read_bytes():raise ValueError(target)
    if not saved_close.is_file():write_text_if_changed(saved_close,target.read_text())
    for n in parts:
        src=SRC/(n+'.lean');saved=archive/src.name
        if saved.exists() and saved.read_bytes()!=src.read_bytes():raise ValueError(src)
    combine(close,[*parts,close])
    for n in parts:(SRC/(n+'.lean')).replace(archive/(n+'.lean'))
    return len(parts)


def restore_square_number_groups(tile):
    archived=SRC/'.olean_box'/'grouped-square-numbers'
    roots=[p.stem.removesuffix('Finish') for p in archived.glob(tile+'*SquarePieces*Finish.lean')]
    roots=[root for root in roots if next(SRC.glob(root+'At*.lean'),None)]
    if roots:
        users=residue_consumers()
        for root in roots:group_square_numbers(root,users)

def compact(tile,kind,n,groups=None,consumers=None):
    table=tile.replace('BoxMargins','BoxTile')+kind+n+'Square'
    parts=input_parts(tile,kind,n+'Square')
    saved=SRC/'.olean_box'/'standalone-square-links';saved.mkdir(exist_ok=True)
    selected=range(max(parts)//8+1) if groups is None else groups
    count=0;merged=0
    consumers=wrapper_consumers() if consumers is None else consumers
    for j in selected:
        name=table+'Check'+str(j);src=SRC/(name+'.lean')
        compiled=SRC/'.olean_box'/(name+'.olean')
        if compiled.is_file() and compiled.stat().st_mtime_ns>=src.stat().st_mtime_ns:continue
        s=src.read_text()
        if 'import '+table+'\n' not in s:continue
        hits=re.findall(r'\('+table+r'Rows\[(\d+)\]\?\.getD 0\)',s)
        if not hits:raise ValueError(name)
        mods=list(dict.fromkeys(parts[int(k)] for k in hits))
        wrappers=[v for v in re.findall(r'^import ('+table+r'Pieces\d+)$',s,re.M)
                  if consumers[v]=={name} and not (SRC/'.olean_box'/(v+'.olean')).is_file()]
        if not(saved/src.name).exists():copy2(src,saved/src.name)
        s=s.replace('import '+table+'\n',''.join('import '+m+'\n' for m in mods))
        for k in hits:s=s.replace('('+table+'Rows['+k+']?.getD 0)',table+'Row'+k)
        src.write_text(s)
        if wrappers:
            combine(name,[*wrappers,name])
            for w in wrappers:
                source=SRC/(w+'.lean');dest=saved/source.name
                if dest.exists() and source.read_bytes()!=dest.read_bytes():raise ValueError(w)
                source.replace(dest)
        count+=1;merged+=len(wrappers)
    return count,merged

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('kind');p.add_argument('factor');p.add_argument('groups',type=int,nargs='*')
    a=p.parse_args();print(compact(a.tile,a.kind,a.factor,a.groups or None))
