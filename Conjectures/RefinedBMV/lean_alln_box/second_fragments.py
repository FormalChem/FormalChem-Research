"""Certify the square-times-factor convolution with bounded partial integer products."""
from functools import lru_cache
import argparse
import json
import pickle
from emit_tile_stages import SRC,write_module
from merged_enclosure import as_int
from flint import fmpz
from square_fragments import literal

@lru_cache(maxsize=2)
def input_tables(tile,kind):
    folder=SRC/'.olean_box'/(tile+'_planes')
    data=json.loads((folder/'layout.json').read_text())
    K,L,d=data['betaCap'],data['qCap'],data['degree'];ep=kind in ('Signed','MajorJet')
    old=2*d+1 if ep else 1;stride=3*d+1 if ep else 1
    w=data['widths'][kind];slots=(L+1)*stride;sets=[]
    for f,g in [('G','H'),('P','Q')]:
        with (folder/(kind+f+'Squares.bin')).open('rb') as fp:
            sq=[fmpz(pickle.load(fp)) for _ in range(K+1)]
        with (folder/(kind+g+'.bin')).open('rb') as fp:
            right=[as_int({i//old*stride+i%old:v for i,v in row.items() if v},w) for row in pickle.load(fp)]
        sets.append((f+'Square',g,sq,right))
    return K,w,slots,sets

def emit(tile,kind,k,span=20,patch=False,q_limit=None,*,return_value=False):
    K,w,full_slots,sets=input_tables(tile,kind)
    z=tile.replace('BoxMargins','BoxTile')+kind;main=z+'Second'+str(k)
    slots=full_slots;data_module='BoxSecondPieces';sound_module='BoxSecondPieceSound'
    slice_term='boxSecondSlice';join='box_second_part_join'
    if q_limit is not None:
        cfg=json.loads((SRC/'.olean_box'/(tile+'_planes')/'layout.json').read_text())
        if patch or not 0<=q_limit<=cfg['qCap']:raise ValueError((k,q_limit))
        stride=3*cfg['degree']+1 if kind in ('Signed','MajorJet') else 1
        slots=stride*(q_limit+1);main+='Prefix'+str(q_limit)
        data_module='BoxPrefixSlices';sound_module='BoxBoundedPrefix'
        slice_term='boxPrefixSlice m';join='box_second_prefix_join'
    mod=fmpz(1)<<(w*slots)
    budget=['set_option maxRecDepth 50000','set_option maxHeartbeats 0',f'private def m : Int := (1 <<< {w*slots}:Nat)','']
    branches=[]
    values=[]
    for fn,gn,sq,h in sets:
        root=main+fn;A=z+fn;B=z+gn;val=0;prev=None;parts=[]
        # Q only has its zeroth beta row. The zero-factor branch in boxSecondSlice
        # avoids evaluating the unused squares along the rest of the diagonal.
        step=k+1 if not any(h[1:]) else span
        for start in range(0,k+1,step):
            stop=min(start+step,k+1);tag=root+'At'+str(stop)
            if q_limit is None:
                contribution=sum(sq[i]*h[k-i] for i in range(start,stop) if h[k-i])
            else:
                contribution=sum((sq[i]%mod)*(h[k-i]%mod) for i in range(start,stop) if h[k-i])
            val=(val+contribution)%mod
            expr=literal(val,w,slots,range(slots),mod).replace('boxRowLiteral ','boxFlatRow ')
            previous=prev+'Value' if prev else '(0:Int)'
            write_module(tag,['BoxFlatRowLiteral',data_module,A,B,*([prev] if prev else [])],budget+[
                f'def {tag}Value : Int := {expr}',
                f'theorem {tag}_checked : ({previous}+{slice_term} {A}Rows {B}Rows {k} {start} {stop-start})%m={tag}Value%m := by decide +kernel'])
            prev=tag;parts.append((start,stop,tag,previous))
        values.append(val)
        v=parts[-1][2]+'Value'
        proof=[f'theorem {root}_value : boxSecondRow m {A}Rows {B}Rows {k}={v}%m := by',
            f'  have h0 : boxSecondSlice {A}Rows {B}Rows {k} 0 0 ≡ 0 [ZMOD m] := rfl']
        for start,stop,tag,old in parts:
            proof.append(f'  have h{stop} := {join} m {A}Rows {B}Rows {k} {start} {stop-start} {old} {tag}Value h{start} {tag}_checked')
        proof.append(f'  exact box_second_part_finish m {A}Rows {B}Rows {k} _ h{k+1}')
        write_module(root,[sound_module,parts[-1][2]],budget+proof);branches.append((root,v))
    (positive,a),(negative,b)=branches
    sign='-' if kind=='Signed' else '+'
    args=f'{z}GSquareRows {z}HRows {z}PSquareRows {z}QRows {k} {str(kind=="Signed").lower()}'
    body=budget+[f'def {main}Value : Int := {a}%m{sign}{b}%m']
    imports=['BoxSecondStage',z+'Output',positive,negative]
    if q_limit is None:
        body.append(f'theorem {main}_value : {z}Output {k}={main}Value :=')
    else:
        body.append(f'private theorem small_word : boxStageF1 m {args}={main}Value :=')
    body.extend([f'  box_f1_from_second_rows m {args}',
                 f'    ({a}%m) ({b}%m) {positive}_value {negative}_value'])
    if q_limit is not None:
        imports.append('BoxBoundedPrefix')
        body.extend([f'theorem {main}_congr : {z}Output {k} ≡ {main}Value [ZMOD m] :=',
            f'  box_f1_prefix_of_word ((1 <<< {w*full_slots}:Nat):Int) m (by decide +kernel) {args} {main}Value small_word'])
    write_module(main,imports,body)
    if patch:link_replay(tile,kind,k)
    if return_value:
        return values[0]-values[1] if kind=='Signed' else values[0]+values[1]
    return main

def link_replay(tile,kind,k,source_text=None):
    """Check the output lanes using the established bounded convolution result."""
    from emit_tile_stages import has_source_record,write_text_if_changed
    tag=tile.replace('BoxMargins','BoxTile')+kind
    main=tag+'Second'+str(k);target=SRC/(tag+'Replay'+str(k)+'.lean')
    text=target.read_text() if source_text is None else source_text
    if 'import '+main+'\n' in text:return
    old=' := by decide +kernel'
    if text.count(old)!=1 or tag+'Output '+str(k) not in text:raise ValueError(target)
    archive=SRC/'.olean_box'/'direct-second-replays';archive.mkdir(exist_ok=True)
    saved=archive/target.name
    if not has_source_record(SRC,'direct-second-replays',target.name):write_text_if_changed(saved,text)
    replacement=' := by\n  simp only ['+main+'_value]\n  decide +kernel'
    write_text_if_changed(target,'import '+main+'\n'+text.replace(old,replacement))


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('kind');p.add_argument('k',type=int)
    p.add_argument('--span',type=int,default=20);p.add_argument('--patch',action='store_true')
    a=p.parse_args();print(emit(a.tile,a.kind,a.k,a.span,a.patch))
