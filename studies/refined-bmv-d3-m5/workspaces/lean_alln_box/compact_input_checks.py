"""Keep a column bound with its packing proof and the scalar mass with its source inputs."""
from bundle_tile_rows import combine
from emit_tile_stages import SRC,write_text_if_changed
from collections import defaultdict
import re

def merge(part,root,consumer):
    path=SRC/(part+'.lean');target=SRC/(root+'.lean');caller=SRC/(consumer+'.lean')
    if not path.is_file():return
    text=caller.read_text();old='import '+part+'\n'
    names=re.findall(r'^theorem (\w+)',path.read_text(),re.M)
    if not names:raise ValueError('no numerical proof in '+part)
    root_text=target.read_text()
    already=all(re.search(r'^theorem '+n+r'\b',root_text,re.M) for n in names)
    if old not in text and (not already or 'import '+root+'\n' not in text):
        raise ValueError((part,consumer))
    archive=SRC/'.olean_box'/'separate-column-checks';archive.mkdir(exist_ok=True)
    for f in [target,caller]:
        saved=archive/f.name
        if not saved.exists():write_text_if_changed(saved,f.read_text())
    # The scalar mass uses definitions from its inputs; the column bound is independent.
    order=[root,part] if root.endswith('Inputs') else [part,root]
    if not already:combine(root,order)
    if 'import '+root+'\n' in text:text=text.replace(old,'')
    else:text=text.replace(old,'import '+root+'\n')
    write_text_if_changed(caller,text)
    saved=archive/path.name
    if saved.exists() and path.read_bytes()!=saved.read_bytes():raise ValueError(part)
    path.replace(saved)

def compact(tile,n,k,packed):
    rec=tile.replace('BoxMargins','BoxTile')+'Source'+n+'Row'+str(k)
    for mode in ('Signed','Major'):
        base=rec+'Grid'+mode
        name=rec+'Column'+mode
        caller=name+'At' if (SRC/(name+'At.lean')).exists() else name
        merge(base+'Bound',base+'Pack',caller)
    merge(packed+'Mass',packed+'Inputs',packed)


def compact_uncompiled(tile,n,indices):
    t=tile.replace('BoxMargins','BoxTile');obj=SRC/'.olean_box';count=0
    users=defaultdict(set)
    for module in SRC.glob('*.lean'):
        with module.open() as f:
            for line in f:
                if line.startswith('namespace '):break
                if line.startswith('import '+t):
                    dependency=line.split()[1]
                    if dependency.endswith(('Bound','NumbersMass')):users[dependency].add(module.stem)
    for k in indices:
        rec=t+'Source'+n+'Row'+str(k)
        if not (SRC/(rec+'ColumnMajor.lean')).exists():continue
        candidates=[t+'Column'+n+'Row'+str(k)+'Numbers',t+'Certified'+n+str(k)+'Numbers']
        packed=next((m for m in candidates if (SRC/(m+'Inputs.lean')).exists()),None)
        if packed is None:raise ValueError(rec)
        if not (SRC/(packed+'Mass.lean')).exists():continue
        touched=[packed,packed+'Inputs',packed+'Mass']
        single=users[packed+'Mass']<={packed}
        for mode in ('Signed','Major'):
            touched.extend(rec+suffix for suffix in ('Grid'+mode+'Bound','Grid'+mode+'Pack','Column'+mode+'At','Column'+mode))
            caller=rec+'Column'+mode
            if (SRC/(caller+'At.lean')).exists():caller+='At'
            single=single and users[rec+'Grid'+mode+'Bound']<={caller}
        if not single or any((obj/(m+'.olean')).exists() for m in touched):continue
        compact(tile,n,k,packed);count+=1
    return count


def norm_users(tile):
    t=tile.replace('BoxMargins','BoxTile')
    users=defaultdict(set)
    for source in SRC.glob('*.lean'):
        with source.open() as stream:
            for line in stream:
                if line.startswith('namespace '):break
                if line.startswith('import '+t):
                    dep=line.split()[1]
                    if dep.endswith('NormFromWord') or (dep.startswith(t+'Column') and dep.endswith('Numbers')):
                        users[dep].add(source.stem)
    return users


def group_norm_links(tile,n,rows,users):
    """Share the imports for the norm equalities and row-field forwarding declarations."""
    t=tile.replace('BoxMargins','BoxTile')
    name=t+'Certified'+n+str(rows.start)+'Numbers'
    root=SRC/(name+'.lean')
    chain=[];obj=SRC/'.olean_box'
    for k in rows:
        norm=t+'Source'+n+'Row'+str(k)+'NormFromWord'
        alias=(t+'Column'+n+'Row'+str(k)+'Numbers') if len(rows)>1 else name
        if users[norm]!={alias} or (alias!=name and users[alias]!={name}):return 0
        chain.extend([norm,alias])
    if chain[-1]!=name:chain.append(name)
    if any((obj/(x+'.olean')).exists() or not (SRC/(x+'.lean')).is_file() for x in chain):return 0
    archive=obj/'grouped-column-norm-links';archive.mkdir(exist_ok=True)
    prior=archive/root.name
    if not prior.exists():write_text_if_changed(prior,root.read_text())
    combine(name,chain)
    for old in chain[:-1]:
        src=SRC/(old+'.lean');dst=archive/src.name
        if dst.exists() and src.read_bytes()!=dst.read_bytes():raise ValueError(old)
        src.replace(dst)
    return len(chain)-1


def grid_dependencies():
    """Find the actual callers of the literal grids and their elementary checks."""
    users=defaultdict(set)
    for path in SRC.glob('*.lean'):
        with path.open() as stream:
            for line in stream:
                if line.startswith('namespace '):break
                if line.startswith('import '):
                    name=line.split()[1]
                    if re.search(r'Grid(?:Signed|Major)(?:Data|Bound|Pack)$',name):
                        users[name].add(path.stem)
    return users


def inline_grid_columns(record):
    from compact_columns import inline_column_literals
    path=SRC/(record+'GridWordsChecked.lean')
    text=path.read_text()
    layout=(SRC/(record.rsplit('Row',1)[0]+'LayoutData.lean')).read_text()
    q_cap=int(re.search(r'BoxSeedLayout := ⟨[0-9]+,([0-9]+),',layout)[1])
    for mode in ('Signed','Major'):
        text=inline_column_literals(text,record+'Grid'+mode,q_cap+1)
    write_text_if_changed(path,text)


def group_grid_columns(record,factor,users,protected=()):
    """Keep both literal arrays and their kernel bounds beside their shared imports."""
    grid=record+'Grid';name=grid+'WordsChecked'
    fields=('Data','Bound') if factor=='P' else ('Data','Pack')
    leaves=[grid+mode+field for mode in ('Signed','Major') for field in fields]
    obj=SRC/'.olean_box';archive=obj/'separate-literal-grid-checks'
    callers={record+'Column'+mode for mode in ('Signed','Major')}
    if factor=='P':callers.update(grid+mode+'Pack' for mode in ('Signed','Major'))
    if any((obj/(leaf+'.olean')).exists() or leaf in protected for leaf in leaves):return 0
    if callers.intersection(protected):return 0
    if not (SRC/(name+'.lean')).exists() and any((obj/(c+'.olean')).exists() for c in callers):return 0
    paths=[SRC/(leaf+'.lean') for leaf in leaves]
    if not all(path.is_file() for path in paths):return 0
    external=set().union(*(users[leaf] for leaf in leaves))-set(leaves)
    if external!=callers:return 0
    edits=[]
    for caller in sorted(callers):
        path=SRC/(caller+'.lean');src=path.read_text();head,body=src.split('namespace ',1)
        deps=head.splitlines(keepends=True);seen=False
        for i,line in enumerate(deps):
            if line.startswith('import ') and line.split()[1] in leaves:
                deps[i]='' if seen else 'import '+name+'\n'
                seen=True
        if not seen:raise ValueError(('missing grid import',caller))
        edits.append((path,''.join(deps)+'namespace '+body))
    archive.mkdir(exist_ok=True)
    for path in paths:
        saved=archive/path.name
        if saved.exists() and saved.read_bytes()!=path.read_bytes():raise ValueError(path)
    for path,_ in edits:
        saved=archive/path.name
        if not saved.exists():write_text_if_changed(saved,path.read_text())
    combine(name,leaves)
    inline_grid_columns(record)
    for path,text in edits:write_text_if_changed(path,text)
    for path in paths:path.replace(archive/path.name)
    return len(leaves)-1


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('tile');parser.add_argument('factor',choices=('G','H','P'))
    parser.add_argument('first',type=int);parser.add_argument('stop',type=int)
    args=parser.parse_args()
    print('compacted uncompiled input rows',compact_uncompiled(args.tile,args.factor,range(args.first,args.stop)))

