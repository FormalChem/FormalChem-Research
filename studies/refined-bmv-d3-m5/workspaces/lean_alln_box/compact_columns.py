"""Keep the checked complete q words after their rounded plane supplies the norm data."""
import re
from pathlib import Path
from emit_tile_stages import SRC,write_module

def emit(tile,n,k,mode):
    t=tile.replace('BoxMargins','BoxTile');z=t+'Source'+n+'Row'+str(k)+'Grid'+mode
    data=z+'Data';words=z+'Words';raw=z+'Raw'
    target=SRC/(data+'.lean')
    if target.read_text().startswith('import BoxBiasedColumnLiteral\n'):return data
    parents=[line.split()[1] for line in target.read_text().splitlines() if line.startswith('import '+data)]
    sources=[target,*[SRC/(p+'.lean') for p in parents]]
    pattern=re.compile(r'^def '+raw+r'(\d+) : Array Int × Int := boxPackedIntArray (\d+) "([-0-9,]*)"')
    rows={}
    for p in sources:
        with p.open() as f:
            for line in f:
                m=pattern.match(line)
                if m:rows[int(m[1])]=(int(m[2]),m[3])
    conf=(SRC/(t+'Source'+n+'LayoutData.lean')).read_text()
    K,L,d,prec,w,stride,_,_=map(int,re.search(r'BoxSeedLayout := ⟨([\d,]+)⟩',conf)[1].split(','))
    if set(rows)!=set(range(L+1)) or any(a!=w or vals.count(',')+1!=stride for a,vals in rows.values()):
        raise ValueError('incomplete physical q-column data: '+z)
    backup=SRC/'.olean_box'/'earlier-raw-grid-certificates';backup.mkdir(exist_ok=True)
    saved=backup/target.name
    if not saved.exists():saved.write_bytes(target.read_bytes())
    body=[f'def {z}WordAt{i} : Int := boxBiasedColumn {w} "{rows[i][1]}"' for i in range(L+1)]
    body.append(f'def {words} : Array Int := #['+','.join(z+'WordAt'+str(i) for i in range(L+1))+']')
    write_module(data,['BoxBiasedColumnLiteral'],body)
    keep={data,z+'Bound',z+'Pack'}
    for old in SRC.glob(z+'*.lean'):
        if old.stem in keep:continue
        dest=backup/old.name
        if dest.exists() and dest.read_bytes()!=old.read_bytes():raise RuntimeError('existing witness differs: '+old.name)
        old.replace(dest)
    return data

def inline_column_literals(text,z,column_count):
    """Substitute the original integer-literal expressions in their array's exact index order."""
    pattern=re.compile(r'^def '+z+r'WordAt(\d+) : Int := (boxBiasedColumn \d+ "[-0-9,]*")\n',re.M)
    rows=pattern.findall(text)
    if not rows:return text
    if [int(i) for i,_ in rows]!=list(range(column_count)):raise ValueError('incomplete column array '+z)
    construction='#['+','.join(z+'WordAt'+i for i,_ in rows)+']'
    old='def '+z+'Words : Array Int := '+construction
    if text.count(old)!=1:raise ValueError('column array has different indices '+z)
    new='def '+z+'Words : Array Int := #[\n  '+',\n  '.join(val for _,val in rows)+'\n]'
    result=pattern.sub('',text).replace(old,new)
    if z+'WordAt' in result:raise ValueError('additional local column reference '+z)
    return result


def merge_literals(tile,n,k,mode):
    """Give a complete row's cached column array a single public definition."""
    from emit_tile_stages import write_text_if_changed
    t=tile.replace('BoxMargins','BoxTile');z=t+'Source'+n+'Row'+str(k)+'Grid'+mode
    data=z+'Data';p=SRC/(data+'.lean')
    text=p.read_text()
    if not text.startswith('import BoxBiasedColumnLiteral\n'):raise ValueError('expected checked column literals')
    if z+'WordAt' not in text:return data
    layout=(SRC/(t+'Source'+n+'LayoutData.lean')).read_text()
    q_cap=int(re.search(r'BoxSeedLayout := ⟨[0-9]+,([0-9]+),',layout)[1])
    merged=inline_column_literals(text,z,q_cap+1)
    if text==merged:return data
    backup=SRC/'.olean_box'/'individual-packed-column-literals';backup.mkdir(exist_ok=True)
    orig=backup/p.name
    if not orig.exists():orig.write_text(text)
    write_text_if_changed(p,merged)
    return data


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('factor');p.add_argument('k',type=int)
    p.add_argument('mode',choices=['Signed','Major']);a=p.parse_args();print(emit(a.tile,a.factor,a.k,a.mode))
