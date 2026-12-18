"""Verify both dyadic fields with one physical raw grid and one rounded grid per beta row."""
import argparse
import re
from emit_tile_stages import SRC,write_module
from make_raw_word_cache import fixture
from column_replays import planes
from bundle_tile_rows import read_module

def emit(tile,n,k,record,inputs,modes=('Signed','Major')):
    t=tile.replace('BoxMargins','BoxTile');c=t+'Source'+n+'Config'
    text=(SRC/(t+'Source'+n+'LayoutData.lean')).read_text()
    K,L,d,prec,w,stride,jw,step=map(int,re.search(r'BoxSeedLayout := ⟨([\d,]+)⟩',text)[1].split(','))
    cfg,tables=planes(tile,n);old=2*d+1
    cache=[SRC/'.olean_box'/f'P198{z}.raw-lanes' for z in ('signed','major')]
    if (tile,n,k)==('BoxMargins149To198High','P',198) and all(p.is_file() for p in cache):
        values=[p.read_text() for p in cache]
    else:
        ww,values=fixture(tile,n,k);assert w==ww
    spec=read_module(record+'Numbers')[1].splitlines();statements={}
    for i,line in enumerate(spec):
        if not line.startswith('theorem '+record+'Numbers_'):continue
        decl=[line]
        while not decl[-1].endswith(':= by'):
            i+=1;decl.append(spec[i])
        statements[line.split()[1].rsplit('_',1)[-1]]=decl
    budget=['set_option maxRecDepth 50000','set_option maxHeartbeats 0']
    out=[]
    for mode in modes:
        major=mode=='Major';m='true' if major else 'false';raw=f'({record}Raw {m})'
        z=record+'Grid'+mode;grid=z+'Raw';ys=z+'Rounded';packed=z+'Words'
        rows=[[0]*stride for _ in range(L+1)]
        for item in filter(None,values[int(major)].split(',')):
            i,v=map(int,item.split(':'));l,j=divmod(i,stride);rows[l][j]=v
        outs=tables['MajorJet' if major else 'Signed'][k];parts=[]
        for i in range(0,L+1,44):
            name=z+'Data'+str(i);body=[]
            for l in range(i,min(i+44,L+1)):
                body += [f'def {grid}{l} : Array Int × Int := boxPackedIntArray {w} "'+','.join(map(str,rows[l]))+'"' ,
                    f'def {ys}{l} : Array Int := boxIntArray "'+','.join(str(outs.get(l*old+j,0)) for j in range(d+1))+'"' ]
            write_module(name,['BoxArrayLiteral'],body);parts.append(name)
        data=z+'Data'
        write_module(data,parts,[
            f'def {grid} : Array (Array Int) := #['+','.join(grid+str(l)+'.1' for l in range(L+1))+']',
            f'def {packed} : Array Int := #['+','.join(grid+str(l)+'.2' for l in range(L+1))+']',
            f'def {ys} : Array (Array Int) := #['+','.join(ys+str(l) for l in range(L+1))+']'])
        bound=z+'Bound'
        write_module(bound,[data,'BoxRawGridData'],[*budget,
            f'theorem {bound}_ok : ∀ v ∈ {packed}.toList, 0≤v ∧ v<(2:Int)^({w}*{stride}) := by decide +kernel'])
        pack=z+'Pack'
        write_module(pack,[data,inputs,'BoxRawGridData'],[*budget,
            f'theorem {pack}_ok : {raw}+boxLaneBias {w} ({stride}*{L+1})=boxShiftedColumns ({w}*{stride}) {packed} := by decide +kernel'])
        local=z+'CellAt'
        props=[f'{d}<(boxGridRow {grid} l).size',
            f'∀ v ∈ (boxGridRow {grid} l).toList, 0≤v+((1 <<< {w}:Nat):Int)/2 ∧ v+((1 <<< {w}:Nat):Int)/2<((1 <<< {w}:Nat):Int)',
            f'{c}.roundedCells (boxGridRow {grid} l) (boxGridRow {ys} l) {k} l {m}']
        define=z+'Check'
        write_module(define,[data,'BoxCellDivisionData','BoxRawGridData',t+'Source'+n+'LayoutData'],[
            f'def {local} (l : Nat) : Prop := ({props[0]} ∧ ({props[1]})) ∧ ({props[2]} ∧ boxShiftedColumn {w} (boxGridRow {grid} l)={packed}[l]?.getD 0)',
            f'instance (l : Nat) : Decidable ({local} l) := by unfold {local}; infer_instance'])
        blocks=[];names=[]
        for start in range(0,L+1,32):
            v=z+'Checks'+str(start);body=budget.copy()
            for i in range(start,min(start+32,L+1),8):
                nn=min(8,L+1-i);th=z+'Rows'+str(i)
                body += [f'theorem {th} : ∀ j : Fin {nn}, {local} ({i}+j.val) := by decide +kernel']
                blocks.append((i,nn,th))
            write_module(v,[define],body);names.append(v)
        shape=z+'Shape'
        body=budget+[f'theorem {shape}_at (l : Nat) (hl : l<{L+1}) : {local} l := by']
        for index,(i,nn,th) in enumerate(blocks):
            pad='  '
            if index+1<len(blocks):
                body.append(f'  by_cases h{i} : l<{i+nn}');pad+='· '
            body += [pad+f'have E : {i}+(l-{i})=l := by omega',
                     pad.replace('· ','  ')+f'simpa only [E] using {th} (⟨l-{i},by omega⟩ : Fin {nn})']
        write_module(shape,names,body)
        cert=z+'Certificate'
        body=budget+[f'private theorem matched : boxGridColumns {w} {grid}={packed} := by',
            f'  apply box_grid_columns_from_rows _ _ _ (by decide +kernel)',
            f'  intro i; have hh : {grid}.size={L+1} := by decide +kernel',
            f'  exact ({shape}_at i.val (hh ▸ i.isLt)).2.2',
            f'theorem {cert}_raw : BoxRawGrid {w} {stride} {d} {L} {raw} {grid} :=',
            f'  ⟨by decide +kernel,by decide +kernel,by rw [matched]; exact {bound}_ok,by rw [matched]; exact {pack}_ok,fun l hl => ({shape}_at l hl).1⟩',
            f'theorem {cert}_rounded (l : Nat) (hl : l<{L+1}) : {props[2]} := ({shape}_at l hl).2.1']
        write_module(cert,[bound,pack,shape,'BoxRawGrid','BoxRawGridValues'],body)
        for field in (('major',) if major else ('signed','norms')):
            name=z+('Norms' if field=='norms' else 'Word');decl=statements[field].copy();decl[0]=decl[0].replace(record+'Numbers_'+field,name+'_ok')
            body=budget+decl
            if field=='signed':body+=['  refine ⟨by decide +kernel, ?_⟩']
            elif field=='norms':body+=['  refine ⟨?_,?_,?_,?_⟩']
            else:body+=['  constructor']
            if field=='norms':
                widths=list(map(int,re.findall(r'normWord\s+\([^\n()]+\)\s+\d+\s+(\d+)','\n'.join(decl))))
                assert len(widths)==4
                for i,v in enumerate(widths):
                    delta=t+'Source'+n+'Charge' if i%2 else '(fun _ _ => 0)'
                    body += [f'  · rw [box_raw_grid_norm {c} {raw} {grid} {k} {v} {delta} {cert}_raw,',
                        f'      box_sum_rounded_cells {c} (boxGridRow {grid}) (boxGridRow {ys}) {k} {v} {delta} {cert}_rounded]',
                        '    decide +kernel']
            else:
                cfgs=[c] if field=='signed' else [t+'Source'+n+'Major',t+'Source'+n+'MajorTotal']
                for conf in cfgs:
                    pad='  ' if field=='signed' else '  · '
                    body += [pad+f'rw [box_raw_grid_word {conf} {raw} {grid} {k} {m} {cert}_raw,',
                        f'      box_pack_rounded_cells {conf} (boxGridRow {grid}) (boxGridRow {ys}) {k} {m} {cert}_rounded]',
                        pad.replace('· ','  ')+'decide +kernel']
            write_module(name,[cert],body);out.append(name)
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('n');p.add_argument('k',type=int);p.add_argument('record');p.add_argument('inputs')
    p.add_argument('--signed',action='store_true');a=p.parse_args();print(emit(a.tile,a.n,a.k,a.record,a.inputs,('Signed',) if a.signed else ('Signed','Major')))
