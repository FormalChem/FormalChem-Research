"""Use bounded symmetric replays on larger words; reuse previously verified spot rows."""
import argparse
import json
from emit_tile_stages import SRC,square_checks
from square_fragments import inputs,half_replay,emit_bounded
from split_numeric_row import input_parts


def metadata(tile):
    return json.loads((SRC/'.olean_box'/(tile+'_planes')/'layout.json').read_text())

def word_length(info,kind):
    return info['widths'][kind]*(3*info['degree']+1)*(info['qCap']+1)

def configure(tile,kind,maximal_span=32):
    if tile=='BoxMargins18To40' or kind not in ('Signed','MajorJet'):return
    cfg=metadata(tile);K=cfg['betaCap'];bits=word_length(cfg,kind)
    small=metadata('BoxMargins18To40')
    direct_budget=(small['betaCap']+1)*word_length(small,'Signed')
    widest=metadata('BoxMargins149To198High')
    span=max(1,min(96,maximal_span*word_length(widest,'Signed')//bits))
    selected=[k for k in range(K+1) if (k+1)*bits>direct_budget]
    if not selected:return
    for n in ('G','P'):
        tag=tile.replace('BoxMargins','BoxTile')+kind+n
        parts=input_parts(tile,kind,n+'Square')
        prepared=None
        for k in selected:
            if (SRC/(tag+'SquareSample'+str(k)+'.lean')).exists():continue
            # The two maximal validation rows retain their measured certificates.
            if tile=='BoxMargins149To198High' and kind=='Signed' and n=='P' and k==197:continue
            z=tag+'SquareRow'+str(k);src=parts[k]
            if (k+1)//2<=span:
                half_replay(tile,n,kind,k,src,z,grouped=True)
            else:
                if prepared is None:prepared=inputs(tile,n,kind)
                emit_bounded(tile,n,kind,k,span,src,z,prepared)
        square_checks(tag,K,bits)
        print(tile,kind,n,'rows',len(selected),'maximum products per interval',span,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('kind',choices=('Signed','MajorJet'))
    p.add_argument('--maximal-span',type=int,default=32)
    a=p.parse_args();configure(a.tile,a.kind,a.maximal_span)
