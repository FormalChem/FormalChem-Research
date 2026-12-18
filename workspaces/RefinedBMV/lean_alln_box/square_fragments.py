"""Bound the kernel memory of a packed square using certified half-convolution prefixes."""
import json
import pickle
from emit_tile_stages import SRC,write_module
from merged_enclosure import as_int,project
from flint import fmpz


def inputs(tile,n,kind):
    p=SRC/'.olean_box'/(tile+'_planes')
    cfg=json.loads((p/'layout.json').read_text())
    d=cfg['degree'];eps=kind in ('Signed','MajorJet')
    old=2*d+1 if eps else 1;stride=3*d+1 if eps else 1
    w=cfg['widths'][kind];L=cfg['qCap']
    with (p/(kind+n+'.bin')).open('rb') as f:plane=pickle.load(f)
    vals=[as_int({idx//old*stride+idx%old:v for idx,v in row.items()},w) for row in plane]
    slots=stride*(L+1)
    indices=[l*stride+j for l in range(L+1) for j in range(2*d+1 if eps else 1)]
    return w,slots,indices,vals


def literal(x,w,slots,indices,mod):
    coeff=project(x%mod,w,indices)
    if (as_int(coeff,w)-x)%mod:
        coeff=project(x%mod,w,range(slots))
        if (as_int(coeff,w)-x)%mod:raise ValueError('invalid centered integer residue')
    fields=','.join(f'{i}:{v}' for i,v in sorted(coeff.items()) if v)
    return f'boxRowLiteral {w} "{fields}"'


def emit(tile,n,kind,k,span=16,prepared=None,target=None):
    w,slots,indices,vals=prepared if prepared is not None else inputs(tile,n,kind)
    mod=fmpz(1)<<(w*slots);head=tile.replace('BoxMargins','BoxTile')+kind+n
    sample=target is None
    root=head+'Square'+('Sample' if sample else 'Pieces')+str(k)
    budget=['set_option maxRecDepth 50000','set_option maxHeartbeats 0','',
            f'private def m : Int := (1 <<< {w*slots}:Nat)','']
    count=(k+1)//2
    prefix=fmpz(0);names=[];blocks=[]
    for start in range(0,count,span):
        size=min(span,count-start);stop=start+size;nm=root+'At'+str(stop)
        prefix=(prefix+sum(vals[i]*vals[k-i] for i in range(start,stop)))%mod
        word=literal(prefix,w,slots,indices,mod)
        previous=names[-1]+'Value' if names else '(0:Int)'
        deps=['BoxSquarePieces',head,*(names[-1:] if names else [])]
        write_module(nm,deps,budget+[
            f'def {nm}Value : Int := {word}',
            f'theorem {nm}_checked : ({previous}+boxSquareSlice m {head}Rows {k} {start} {size})%m=',
            f'    {nm}Value%m := by decide +kernel'])
        names.append(nm);blocks.append((start,size,nm,previous))
    v=names[-1]+'Value' if names else '(0:Int)'
    full=(2*prefix+(vals[k//2]**2 if k%2==0 else 0))%mod
    if sample:
        z=root+'Value';src=root+'Data'
        write_module(src,['BoxRowLiteral'],[f'def {z} : Int := '+literal(full,w,slots,indices,mod)])
    else:
        src,z=target
    close=root+'Finish'
    write_module(close,['BoxSquarePieces',head,src,*names[-1:]],budget+[
        f'theorem {close}_checked : (2*{v}+boxSquareDiagonal {head}Rows {k})%m={z}%m := by decide +kernel'])
    body=budget+[f'theorem {root}_checked : {z}%m=boxSquareRow m {head}Rows {k} := by',
        f'  have h0 : boxSquareSlice m {head}Rows {k} 0 0 ≡ 0 [ZMOD m] := by rfl']
    for start,size,nm,prev in blocks:
        body += [f'  have h{start+size} := box_square_part_join m {head}Rows {k} {start} {size} {prev} {nm}Value h{start} {nm}_checked']
    body += [f'  exact box_square_part_finish m {head}Rows {k} {v} {z} h{count} {close}_checked']
    write_module(root,['BoxSquarePieceSound',close],body)
    return root,names

def emit_bounded(tile,n,kind,k,span,src,z,prepared=None,grouped=False,*,prefixes=None,first_full=False):
    w,slots,indices,vals=prepared if prepared is not None else inputs(tile,n,kind)
    mod=fmpz(1)<<(w*slots);head=tile.replace('BoxMargins','BoxTile')+kind+n
    root=head+'SquarePieces'+str(k)
    budget=['set_option maxRecDepth 50000','set_option maxHeartbeats 0',f'private def m : Int := (1 <<< {w*slots}:Nat)','']
    count=(k+1)//2
    if count<=span:return half_replay(tile,n,kind,k,src,z,grouped)
    prefix=fmpz(0);names=[];steps=[];start=0
    while count-start>span:
        size=span if first_full else ((count-start)%span or span)
        stop=start+size;nm=root+'At'+str(stop)
        if prefixes is None:
            prefix=(prefix+sum(vals[i]*vals[k-i] for i in range(start,stop)))%mod
        else:
            prefix=prefixes[stop]
        previous=names[-1]+'Value' if names else '(0:Int)'
        write_module(nm,['BoxPlainSquare',head,*names[-1:]],budget+[
            f'def {nm}Value : Int := '+literal(prefix,w,slots,indices,mod),
            f'theorem {nm}_checked : ({previous}+boxPlainSquareSlice {head}Rows {k} {start} {size})%m=',
            f'    {nm}Value%m := by decide +kernel'])
        names.append(nm);steps.append((start,size,nm,previous));start=stop
    last=count-start;v=names[-1]+'Value'
    final=f'({v}+boxPlainSquareSlice {head}Rows {k} {start} {last})'
    close=root+'Finish'
    write_module(close,['BoxPlainSquare',head,src,names[-1]],budget+[
        f'theorem {close}_checked : (2*{final}+boxSquareDiagonal {head}Rows {k})%m={z}%m := by decide +kernel'])
    body=budget+[f'theorem {root}_checked : {z}%m=boxSquareRow m {head}Rows {k} := by',
        f'  have h0 : boxSquareSlice m {head}Rows {k} 0 0 ≡ 0 [ZMOD m] := by rfl']
    for i,size,tag,prev in steps:
        body += [f'  have h{i+size} := box_square_plain_join m {head}Rows {k} {i} {size} {prev} {tag}Value h{i} {tag}_checked']
    body += [f'  have h{count} := box_square_plain_join m {head}Rows {k} {start} {last} {v} {final} h{start} rfl',
             f'  exact box_square_part_finish m {head}Rows {k} {final} {z} h{count} {close}_checked']
    write_module(root,['BoxPlainSquareSound',close],body)
    return root


def half_replay(tile,n,kind,k,src,z,grouped=False):
    cfg=json.loads((SRC/'.olean_box'/(tile+'_planes')/'layout.json').read_text())
    eps=kind in ('Signed','MajorJet');stride=3*cfg['degree']+1 if eps else 1
    bits=cfg['widths'][kind]*stride*(cfg['qCap']+1)
    head=tile.replace('BoxMargins','BoxTile')+kind+n;root=head+'SquarePieces'+str(k)
    budget=['set_option maxRecDepth 50000','set_option maxHeartbeats 0',f'private def m : Int := (1 <<< {bits}:Nat)','']
    h=f'boxPlainSquareSlice {head}Rows {k} 0 {(k+1)//2}'
    write_module(root+'Numbers',['BoxPlainSquare',head,src],budget+[
        f'theorem {root}_finish : (2*({h})+boxSquareDiagonal {head}Rows {k})%m={z}%m := by decide +kernel'])
    if grouped:return root+'Numbers'
    write_module(root,[root+'Numbers','BoxPlainSquareSound'],budget+[
        f'theorem {root}_checked : {z}%m=boxSquareRow m {head}Rows {k} :=',
        f'  box_square_part_finish m {head}Rows {k} ({h}) {z} (box_plain_square_mod ..) {root}_finish'])
    return root


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('factor');p.add_argument('kind');p.add_argument('k',type=int)
    p.add_argument('--span',type=int,default=16)
    a=p.parse_args();r,blocks=emit(a.tile,a.factor,a.kind,a.k,a.span);print(r,len(blocks),flush=True)
