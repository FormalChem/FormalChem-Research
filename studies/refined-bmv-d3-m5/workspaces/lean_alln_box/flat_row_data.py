"""Materialize large uncompiled packed rows as single integer literals."""
import os
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from emit_tile_stages import SRC,find_source_record

PACKED=re.compile(r'BoxTile(?:149To198High|199To279)(?:Signed|MajorJet)[GHPQ](?:Square)?Part\d+$')
RESIDUE=re.compile(r'BoxTile(?:149To198High|199To279)(?:Signed|MajorJet)(?:[GP]SquarePieces\d+|Second\d+[GP]Square)At\d+$')
LANE=re.compile(r'(?:^|,)(\d+):')

@lru_cache(maxsize=None)
def literal_owners(tile):
    owners = {}
    for source in SRC.glob(tile+"*Part*.lean"):
        if not PACKED.fullmatch(source.stem):
            continue
        record = find_source_record(SRC, "bundled-literal-parts", source.stem+".json")
        if record:
            for part in json.loads(record.read_text())[1:]:
                if not (SRC/(part+".lean")).is_file():
                    owners[part] = source.stem
    return owners

def convert(paths=None):
    obj=SRC/'.olean_box';archive=obj/'fragmented-row-literals';archive.mkdir(exist_ok=True)
    count=0;size=0;words=0
    files=paths if paths is not None else SRC.glob('BoxTile*.lean')
    with TemporaryDirectory(dir=obj) as td:
        tmp=Path(td)/'packed.lean'
        for file in files:
            n=file.stem
            if not (PACKED.fullmatch(n) or RESIDUE.fullmatch(n)):continue
            compiled=obj/(n+'.olean')
            if compiled.is_file() and compiled.stat().st_mtime_ns>=file.stat().st_mtime_ns:continue
            s=file.read_text()
            if 'boxRowLiteral ' not in s:continue
            for match in re.finditer(r'boxRowLiteral \d+ "([^"]*)"',s):
                prev=-1
                for lane in LANE.finditer(match[1]):
                    i=int(lane[1])
                    if i<=prev:raise ValueError((n,i,prev))
                    prev=i
                words+=1
            backup=archive/file.name
            if not backup.exists():os.link(file,backup)
            elif backup.read_text()!=s:raise ValueError('earlier source differs: '+n)
            out=s.replace('boxRowLiteral ','boxFlatRow ')
            if 'import BoxFlatRowLiteral\n' not in out:out='import BoxFlatRowLiteral\n'+out
            tmp.write_text(out);os.replace(tmp,file)
            count+=1;size+=len(s)
    return count,words,size

def rejoin_parts(groups):
    """Retain the row declarations while sharing one module across adjacent literal files."""
    from bundle_tile_rows import read_module
    from emit_tile_stages import write_module,write_text_if_changed
    from split_numeric_row import input_parts
    archive=SRC/'.olean_box'/'bundled-literal-parts';archive.mkdir(exist_ok=True)
    replacements={}
    for names in groups:
        owner=names[0]
        if not any((SRC/(n+'.lean')).exists() for n in names[1:]):continue
        imports=[];bodies=[]
        tag=owner.rsplit('Part',1)[0]
        for n in names:
            part=SRC/(n+'.lean');saved=archive/part.name
            deps,body=read_module(n)
            if not all(not l or (l.startswith('def '+tag+'Row') and ' : Int := boxFlatRow ' in l)
                       for l in body.splitlines()):raise ValueError('non-literal data in '+n)
            if saved.exists():
                if saved.read_bytes()!=part.read_bytes():raise ValueError('original literal differs: '+n)
            elif n==owner:os.link(part,saved)
            imports.extend(deps);bodies.append(body)
        write_module(owner,list(dict.fromkeys(imports)),bodies)
        for n in names[1:]:replacements[n]=owner
        write_text_if_changed(archive/(owner+'.json'),json.dumps(names))
    if not replacements:return 0
    owners=set(replacements.values())
    for file in SRC.glob('*.lean'):
        head=[]
        with file.open() as source:
            for line in source:
                if line.startswith('namespace '):break
                head.append(line)
        if not any(l.startswith('import ') and l.split()[1] in replacements for l in head):continue
        before=''.join(head);updated=[];seen=set()
        for line in head:
            if line.startswith('import '):
                old=line.split()[1];new=replacements.get(old,old)
                if new in owners:
                    if new in seen:continue
                    seen.add(new);line='import '+new+'\n'
            updated.append(line)
        backup=archive/(file.stem+'.imports')
        if not backup.exists():write_text_if_changed(backup,before)
        write_text_if_changed(file,''.join(updated)+file.read_text()[len(before):])
    for name in replacements:
        part=SRC/(name+'.lean');saved=archive/part.name
        if saved.exists() and saved.samefile(part):
            # The original already has its own permanent archive link.
            # Move the active link to a separate name without deleting that archive.
            link_dir=archive/'original-links';link_dir.mkdir(exist_ok=True)
            part.replace(link_dir/part.name)
        else:
            if saved.exists() and part.read_bytes()!=saved.read_bytes():raise ValueError(name)
            part.replace(saved)
    input_parts.cache_clear()
    literal_owners.cache_clear()
    return len(replacements)


def pack_uncompiled_parts(tile):
    from collections import defaultdict
    obj=SRC/'.olean_box';tables=defaultdict(list);protected=set()
    for request in [*(obj/'build-requests').glob('*.json'),*(obj/'build-requests').glob('*.running')]:
        protected.update(json.loads(request.read_text())[1:])
    for file in SRC.glob('*.lean'):
        if not (obj/(file.stem+'.olean')).is_file():continue
        with file.open() as source:
            for line in source:
                if line.startswith('namespace '):break
                if line.startswith('import '+tile):protected.add(line.split()[1])
    for file in SRC.glob(tile+'*Part*.lean'):
        if PACKED.fullmatch(file.stem):tables[file.stem.rsplit('Part',1)[0]].append(file)
    groups=[]
    for parts in tables.values():
        block=[];total=0;previous=-1
        for file in sorted(parts,key=lambda f:int(f.stem.rsplit('Part',1)[1])):
            i=int(file.stem.rsplit('Part',1)[1]);size=file.stat().st_size
            blocked=file.stem in protected or (obj/(file.stem+'.olean')).exists()
            if blocked or i!=previous+1 or len(block)>=8 or total+size>15_500_000:
                if len(block)>1:groups.append(block)
                block=[];total=0
            if not blocked:block.append(file.stem);total+=size
            previous=i
        if len(block)>1:groups.append(block)
    return len(groups),rejoin_parts(groups)


def restore_literal_groups(tile):
    archive=SRC/'.olean_box'/'bundled-literal-parts'
    groups=[json.loads(p.read_text()) for p in archive.glob(tile+'*Part*.json')]
    return rejoin_parts(groups)


if __name__=='__main__':print('flat row modules, words, source bytes',*convert(),flush=True)
