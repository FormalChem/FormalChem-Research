"""Read the norm plane and its totals from a kernel-checked signed jet plane."""
import re
from emit_tile_stages import SRC,has_source_record,write_module
from column_replays import planes
from bundle_tile_rows import read_module
from split_numeric_row import input_parts

DIRECT_CHECK=':= by decide +kernel'
BIT_CHECK=':= by\n  simp only [box_rounded_norm_bit]\n  decide +kernel'

def bit_norm_checks(text):
    if text.count('import BoxRoundedNormData\n')!=1:raise ValueError('expected one norm reader import')
    lines=text.replace('import BoxRoundedNormData\n','import BoxBitNorm\n').splitlines(keepends=True)
    matches=0
    for i,line in enumerate(lines):
        if line.startswith('theorem ') and 'boxRoundedNorm ' in line and line.rstrip().endswith(DIRECT_CHECK):
            lines[i]=line.replace(DIRECT_CHECK,BIT_CHECK)
            matches+=1
    if not matches:raise ValueError('no closed norm bounds found')
    return ''.join(lines)

def emit(tile,n,k,record,signed_module,signed_theorem,*,checked_cfg=None,checked_width=None,checked_word=None,checked_part=None,checked_term=None,use_bits=None):
    t=tile.replace('BoxMargins','BoxTile');root=record+'NormFromWord'
    cfg,table=planes(tile,n)
    d,L,w=cfg['degree'],cfg['qCap'],checked_width or cfg['widths']['Signed']
    stride=3*d+1;slots=stride*(L+1);c=checked_cfg or t+'Source'+n+'Config';word=checked_word or t+'Signed'+n+'Row'+str(k)
    part=checked_part or input_parts(tile,'Signed',n)[k];accepted=checked_term or signed_theorem+'.2';vals=root+'Values';data=root+'Data';rows=table['LowerNorm'][k]
    if use_bits is None:use_bits=has_source_record(SRC,'division-norm-column-sources',root+'Checks.lean')
    proof=BIT_CHECK if use_bits else DIRECT_CHECK
    write_module(data,['BoxArrayLiteral','BoxRoundedNormData',part],[f'def {vals} : Array Int := boxIntArray "'+
        ','.join(str(rows.get(l,0)) for l in range(L+1))+'"'])
    budget=['set_option maxRecDepth 50000','set_option maxHeartbeats 0']
    checks=[];body=budget.copy()
    for i in range(0,L+1,16):
        length=min(16,L+1-i);h=root+'Block'+str(i)
        body.append(f'theorem {h} : ∀ j : Fin {length}, boxRoundedNorm {w} {slots} {stride} {d} ({i}+j.val) {word}={vals}[{i}+j.val]?.getD 0 {proof}')
        checks.append((i,length,h))
    checksmod=root+'Checks'
    write_module(checksmod,[data,'BoxBitNorm'] if use_bits else [data],body)
    original=read_module(record+'Numbers')[1].splitlines()
    i=next(i for i,l in enumerate(original) if l.startswith('theorem '+record+'Numbers_norms '))
    stmt=[original[i].replace(record+'Numbers_norms',root+'_ok')]
    while not stmt[-1].endswith(':= by'):
        i+=1;stmt.append(original[i])
    widths=list(map(int,re.findall(r'normWord\s+\([^\n()]+\)\s+\d+\s+(\d+)','\n'.join(stmt))))
    if len(widths)!=4:raise ValueError(widths)
    body=budget+[f'private theorem cells (l : Nat) (hl : l<{L+1}) : boxRoundedNorm {w} {slots} {stride} {d} l {word}={vals}[l]?.getD 0 := by']
    for idx,(i,length,h) in enumerate(checks):
        pad='  '
        if idx+1<len(checks):
            body.append(f'  by_cases h{i} : l<{i+length}');pad+='· '
        body += [pad+f'have E : {i}+(l-{i})=l := by omega',
                 pad.replace('· ','  ')+f'simpa only [E] using {h} (⟨l-{i},by omega⟩ : Fin {length})']
    body += [f'private theorem fits : {c}.roundFits {k} := by decide +kernel',*stmt,'  refine ⟨?_,?_,?_,?_⟩']
    for idx,width in enumerate(widths):
        delta=t+'Source'+n+'Charge' if idx%2 else '(fun _ _ => 0)'
        body += [f'  · change {c}.normWord ({record}Raw false) {k} {width} {delta} = _',f'    rw [box_norm_with_columns {c} ({record}Raw false) {word} {k} {width} {delta}',
                 f'      (fun l => {vals}[l]?.getD 0) (by decide +kernel) (by decide +kernel) fits {accepted} cells]',
                 '    decide +kernel']
    write_module(root,[checksmod,'BoxRoundedRead',signed_module],body)
    return root

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('factor');p.add_argument('k',type=int);p.add_argument('record');p.add_argument('module');p.add_argument('signed')
    v=p.parse_args();print(emit(v.tile,v.factor,v.k,v.record,v.module,v.signed))
