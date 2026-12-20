"""Reuse checked q-column literals for the several rounded fields of a wide factor row."""
import argparse
import re
from pathlib import Path
from emit_tile_stages import SRC, write_module
from make_raw_word_cache import fixture
from make_fast_cache_axes import word
from bundle_tile_rows import read_module

def emit(tile, n, k, record, inputs, modes=('Signed','Major')):
    t=tile.replace('BoxMargins','BoxTile')
    c=t+'Source'+n+'Config'
    layout=(SRC/(t+'Source'+n+'LayoutData.lean')).read_text()
    nums=re.search(r'BoxSeedLayout := ⟨([\d,]+)⟩',layout)
    K,L,d,p,w,stride,jw,js=map(int,nums[1].split(','))
    spec=read_module(record+'Numbers')[1].splitlines()
    theorem={}
    for i,line in enumerate(spec):
        if line.startswith('theorem '+record+'Numbers_'):
            decl=[line]
            while not decl[-1].endswith(':= by'):
                i+=1
                decl.append(spec[i])
            theorem[line.split()[1].rsplit('_',1)[-1]]=decl
    cache=[SRC/'.olean_box'/f'P198{z}.raw-lanes' for z in ('signed','major')]
    if tile=='BoxMargins149To198High' and n=='P' and k==198 and all(p.exists() for p in cache):
        values=[p.read_text() for p in cache]
    else:
        width,values=fixture(tile,n,k)
        if w!=width:raise ValueError((w,width))
    out=[]
    for mode in modes:
        major=mode=='Major';m='true' if major else 'false'
        z=record+'Material'+mode
        nums=values[int(major)]
        cells=[[] for _ in range(L+1)]
        if nums:
            for item in nums.split(','):
                index,value=map(int,item.split(':'));l,j=divmod(index,stride)
                cells[l].append((j,value))
        chunks=[]
        for i in range(0,L+1,12):
            mod=z+'Data'+str(i)
            lines=[f'def {z}Col{l} : Int := {word(w,cells[l])}' for l in range(i,min(i+12,L+1))]
            write_module(mod,['BoxRowLiteral'],lines);chunks.append(mod)
        data=z+'Data'
        write_module(data,['BoxRoundColumns',*chunks],[
            f'def {z}Bias : Int := boxLaneBias {w} {stride}',
            f'def {z}Cols : Array Int := #['+',\n  '.join(f'{z}Col{l}+{z}Bias' for l in range(L+1))+']',
            f'def {z}Small (l : Nat) : Int := (({z}Cols[l]?.getD 0) % ((2:Int)^({w}*{d+1})))'])
        budget=['set_option maxHeartbeats 0','set_option maxRecDepth 60000']
        raw=f'({record}Raw {m})';xs=z+'Cols';base=f'((2:Int)^({w}*{stride}))'
        bound=z+'Bound'
        write_module(bound,[data],[*budget,f'theorem {bound}_ok : ∀ v ∈ {xs}.toList, 0≤v ∧ v<{base} := by decide +kernel'])
        bind=z+'Bind'
        write_module(bind,[inputs,data,'BoxMaterialColumns'],[*budget,
            f'theorem {bind}_ok : {raw}+boxLaneBias {w} ({stride}*{L+1})=boxColumnPack {base} {xs} := by decide +kernel'])
        cell=z+'Cell'
        write_module(cell,[bound,bind],[*budget,
            f'theorem {cell}_at (l : Nat) (hl : l<{L+1}) : {c}.sourceColumn {raw} l={z}Small l :=',
            f'  box_material_column {c} {raw} {xs} (by decide +kernel) (by decide +kernel) {bound}_ok {bind}_ok l hl'])
        for family in (('major',) if major else ('signed','norms')):
            name=z+'Check'+family.capitalize()
            decl=theorem[family].copy()
            decl[0]=decl[0].replace(record+'Numbers_'+family,name+'_ok')
            # Let the numerical replay use local column values directly; the source identity
            # has already been checked in the common binding theorem above.
            if family=='signed':
                proofs=[f'  refine ⟨by decide +kernel, ?_⟩',
                    f'  rw [box_material_round {c} {raw} {k} {m} _ {cell}_at]','  decide +kernel']
            elif family=='major':
                proofs=['  constructor']
                for cfg in [t+'Source'+n+'Major',t+'Source'+n+'MajorTotal']:
                    proofs.extend([f'  · rw [box_material_round {cfg} {raw} {k} {m} _ {cell}_at]','    decide +kernel'])
            else:
                proofs=['  refine ⟨?_, ?_, ?_, ?_⟩']
                width=[int(z) for z in re.findall(r'normWord\s+\([^\n()]+\)\s+\d+\s+(\d+)','\n'.join(decl))]
                if len(width)!=4:raise ValueError(width)
                for idx,ww in enumerate(width):
                    delta= t+'Source'+n+'Charge' if idx%2 else '(fun _ _ => 0)'
                    proofs.extend([f'  · rw [box_material_norm {c} {raw} {k} {ww} {delta} _ {cell}_at]','    decide +kernel'])
            write_module(name,[cell],[*budget,*decl,*proofs]);out.append(name)
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('n');p.add_argument('k',type=int)
    p.add_argument('record');p.add_argument('inputs');p.add_argument('--signed',action='store_true')
    a=p.parse_args();print(emit(a.tile,a.n,a.k,a.record,a.inputs,('Signed',) if a.signed else ('Signed','Major')))
