"""Prepare bounded column-by-column G and H inputs on the high-precision rectangle."""
from bundle_tile_rows import ranges
from emit_tile_stages import SRC
from fast_column_inputs import configure_group,combine_headers
from compact_input_checks import compact

TILE='BoxMargins149To198High'

def configure(factor,first,last,*,compact_checks=False):
    t=TILE.replace('BoxMargins','BoxTile');count=0
    for indices in ranges(198,factor):
        if not first<=indices.start<=last:continue
        records=[t+'Source'+factor+'Row'+str(k) for k in indices]
        head=t+'Certified'+factor+str(indices.start)+'Numbers'
        group=SRC/(head+'.lean')
        if group.is_file() and all('theorem '+r+'NormFromWord_ok :' in group.read_text() for r in records):
            count+=len(indices)
            continue
        expected=([t+'Column'+factor+'Row'+str(k)+'Numbers' for k in indices] if len(indices)>1
                  else [records[0]+'ColumnMajor'])
        complete=group.is_file() and all('import '+mod+'\n' in group.read_text() for mod in expected)
        if not complete or not all((SRC/(r+field+'.lean')).exists() for r in records
                                   for field in ('ColumnSigned','ColumnMajor','NormFromWord')):
            configure_group(TILE,factor,indices)
        for k in indices:
            record=t+'Source'+factor+'Row'+str(k)
            if not (SRC/(record+'ColumnSigned.lean')).is_file():raise ValueError(record)
            name=(t+'Certified'+factor+str(k)+'Numbers' if len(indices)==1 else t+'Column'+factor+'Row'+str(k)+'Numbers')
            if compact_checks:compact(TILE,factor,k,name)
            combine_headers(TILE,factor,k)
        count+=len(indices)
        if count%16==0:print(factor,indices.stop-1,'prepared',flush=True)
    return count

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('first',type=int);p.add_argument('last',type=int)
    p.add_argument('--compact',action='store_true');a=p.parse_args()
    for factor in ('H','G'):
        print(factor,configure(factor,a.first,a.last,compact_checks=a.compact),'rows',flush=True)
