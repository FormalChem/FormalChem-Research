"""Replace a physical row bundle's repeated input roundings with certified dyadic grids."""
from pathlib import Path
import re
from bundle_tile_rows import separate_numeric_fields,combine,use_measured_row
from emit_tile_stages import write_module
from raw_grid_replay import emit
from link_row_field import bind

def bundle_fields(packed):
    names=[packed+field for field in ('Signed','Norms','Major')]
    if not all((Path(__file__).resolve().parent/(m+'.lean')).is_file() for m in names):
        return
    combine(packed,[*names,packed])
    base=Path(__file__).resolve().parent
    archive=base/'.olean_box'/'separate-grid-field-aliases';archive.mkdir(exist_ok=True)
    for m in names:
        src=base/(m+'.lean');dst=archive/src.name
        if dst.exists() and src.read_bytes()!=dst.read_bytes():
            raise RuntimeError('different stored field alias '+m)
        src.replace(dst)


def configure(tile,n,rows,*,material_columns=False):
    t=tile.replace('BoxMargins','BoxTile');head=t+'Certified'+n+str(rows.start)
    if len(rows)==1 and use_measured_row(head,t,n,rows.start):return head
    pure=[];semantic=[];per_row=[]
    for k in rows:
        packed=head+'Numbers' if len(rows)==1 else t+'Grid'+n+'Row'+str(k)+'Numbers'
        raw=t+'Local'+n+'Row'+str(k);mass=t+'Upper'+n+'Row'+str(k);source=t+'Source'+n+'Row'+str(k)
        individual=[raw+'Data',mass+'Data',source+'Numbers']
        separate_numeric_fields(packed,individual)
        if material_columns:
            from material_column_replay import emit as emit_columns
            fields=emit_columns(tile,n,k,source,packed+'Inputs')
        else:
            fields=emit(tile,n,k,source,packed+'Inputs')
        for key,mod in zip(('signed','norms','major'),fields):
            bind(tile,n,k,key,mod,packed)
        bundle_fields(packed)
        per_row.append(packed)
        pure.extend(individual);semantic.extend([raw,mass,source])
    if len(rows)>1:write_module(head+'Numbers',per_row,[])
    if n=='P' and len(rows)==1:
        base=Path(__file__).resolve().parent
        factor=base/(t+'FactorP.lean')
        # A shared physical proof already exports the original row declarations.
        # Regenerate its adapter when changing one numerical row in that group.
        if factor.is_file():
            pattern=rf'^import {t}CertifiedP(\d+)To(\d+)$'
            for a,b in re.findall(pattern,factor.read_text(),re.M):
                lo,hi=int(a),int(b)
                if lo<=rows.start<=hi:
                    from combine_factor_links import semantic_group
                    return semantic_group(tile,'P',range(lo,hi+1))
    combine(head,semantic,{p:head+'Numbers' for p in pure})
    return head

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('factor')
    p.add_argument('start',type=int);p.add_argument('stop',type=int)
    p.add_argument('--columns',action='store_true')
    p.add_argument('--individual',action='store_true')
    a=p.parse_args()
    batches=([range(k,k+1) for k in range(a.start,a.stop)] if a.individual else [range(a.start,a.stop)])
    for rows in batches:
        print(configure(a.tile,a.factor,rows,material_columns=a.columns),flush=True)
