"""Generate finite axis enclosures and the fixed sparse matrix for either strip."""
import argparse
from itertools import groupby
from math import comb
import re
from generate_groups import grouped
from generate_placements import store
from generate_terms import HERE, NS, append_parts, interior_square, q_chart
from taylor_certificate import axis_jets, coefficient_table

B=1<<512
ROW_FILE=96
LEAF=8

def integer(x):
    return ('-' if x<0 else '')+hex(abs(int(x)))

def tree(names,join='TableSlice.join'):
    if len(names)==1:return names[0]
    n=len(names)//2
    return f'({join} {tree(names[:n],join)} {tree(names[n:],join)})'

def leaf_source(lines, prefix, entries, start, pred, default, typ):
    name=f'{prefix}Leaf{start}'
    lines += [f'private def {name}Items : List {typ} := ['+','.join(entries)+']',
              f'private theorem {name}OK : CheckedRange ({pred}) {start} {len(entries)} {name}Items := ⟨rfl,by decide +kernel⟩',
              f'private def {name} : TableSlice ({pred}) {start} {len(entries)} := TableSlice.leaf _ {name}Items {default} _ _ {name}OK']
    return name

def basis_files(bases,side,shift):
    scope=NS+'.Phase4AStrip.Jets.'+side
    pred='fun _ (b : Basis) => b.valid'; chunks=[];imports=[]
    for start in range(0,len(bases),ROW_FILE):
        lines=[];leaves=[]
        for q in range(start,min(len(bases),start+ROW_FILE),LEAF):
            data=[]
            for m,u,d in bases[q:q+LEAF]:
                moments=[3**(j+d)*sum((-1)**(d-i)*comb(d,i)*(u+i)**(j+d) for i in range(d+1)) for j in range(33)]
                assert min(moments)>=0
                data.append(f'⟨{3*shift+m},{u},{d},#['+','.join(map(integer,moments))+']⟩')
            leaves.append(leaf_source(lines,'basis',data,q,pred,'defaultBasis','Basis'))
        name=f'basisPart{start//ROW_FILE}';module=f'Phase4AJet{side}Basis{start//ROW_FILE}'
        lines.append(f'def {name} : TableSlice ({pred}) {start} {min(len(bases)-start,ROW_FILE)} := '+tree(leaves))
        store(module,['Phase4AJetSlice'],scope,lines);chunks.append(name);imports.append(module)
    store(f'Phase4AJet{side}Basis',imports,scope,
          [f'def basisBank : TableSlice ({pred}) 0 {len(bases)} := '+tree(chunks)])
    print('basis count',len(bases),flush=True)

def groups_files(poly,bases,targets,entries,side,rev,shift):
    scope=NS+'.Phase4AStrip.Jets.'+side
    lean_rev=str(rev).lower()
    original=interior_square();gb=grouped(poly);keys=sorted(grouped(original).keys()|gb.keys())
    words=sorted(key for key in poly if key[1])
    for m,u,y,h in keys:
        words.extend((-m,0,u,v,0,y,z,z+h) for v,z,_ in gb[m,u,y,h])
    assert len(words)==(149732 if rev else 146747)
    ix={b:i for i,b in enumerate(bases)};wts=[B**h*(1+B)**(14-h) for h in range(15)]
    parts=[];valid=[];modules=[];maxmass=0;segments=0
    for chunk in range((len(targets)+7)//8):
        text=(HERE/f'Phase4A{side}Target{chunk}.lean').read_text()
        block_pat=r'def (b\d+m\d+) : Block := ⟨-?\d+,\[([^\]]*)\],'
        blocks={m[1]:list(map(int,m[2].split(','))) for m in re.finditer(block_pat,text)}
        lines=['open '+NS+'.Phase4AStrip.'+side];gnames=[];checks=[]
        for m in re.finditer(r'def axis(\d+) : Target := ⟨\((-?\d+),(\d+),(\d+)\),\[([^\]]*)\]⟩',text):
            idx=int(m[1]);axis=tuple(map(int,m.groups()[1:4]));assert axis==targets[idx]
            ids=[i for bn in m[5].split(',') for i in blocks[bn]]; segs=[]; mass=0; ledger={}
            def basisid(i):
                m0,r,u,v,unused,y,z,e=words[i]
                if rev:m0,r,u,v,y,z=r,m0,v,u,z,y
                assert not unused and (r,v,z)==axis
                return ix[m0,u,y]
            for pos,(bi,elems) in enumerate(groupby(ids,key=basisid)):
                run=list(elems);w=0;a=0
                for i in run:
                    key=words[i];e=key[-1]
                    c=poly[key]*5184;assert c.denominator==1
                    v=int(c)*22**(14-e);w+=v*wts[e];a+=abs(v)
                    ledger[bi,e]=ledger.get((bi,e),0)+v
                seg=f'g{idx}seg{pos}';segs.append(seg);mass+=a
                lines.append(f'private def {seg} : Segment := ⟨{bi},['+','.join(map(str,run))+f'],{integer(w)},{integer(a)}⟩')
            for (bi,e),v in ledger.items(): assert v==2*entries[bi,idx][e]
            assert mass==2*sum(sum(map(abs,v)) for (bi,gi),v in entries.items() if gi==idx)
            group=f'matrixAxis{idx}';gnames.append(group);checks.append(group+'_ok');segments+=len(segs);maxmass=max(maxmass,mass.bit_length())
            lines += [f'def {group} : Group := ⟨['+','.join(segs)+']⟩',
                      f'theorem {group}_ok : {group}.check axis{idx} {lean_rev} {shift} {len(bases)} basisBank.get=true := by decide +kernel']
        nm=f'matrixPart{chunk}';mod=f'Phase4AJet{side}Group{chunk}';parts.append(nm);valid.append(nm+'_linked');modules.append(mod)
        witness='List.Forall₂.nil'
        for q in reversed(checks):witness=f'(List.Forall₂.cons {q} {witness})'
        lines += [f'def {nm} : List Group := ['+','.join(gnames)+']',
                  f'theorem {nm}_linked : List.Forall₂ (fun g t => g.check t {lean_rev} {shift} {len(bases)} basisBank.get=true) {nm} targets{chunk} := '+witness]
        store(mod,['Phase4AJetMatrixData',f'Phase4AJet{side}Basis',f'Phase4A{side}TargetPart{chunk}'],scope,lines)
    pf=valid[-1]
    for q in reversed(valid[:-1]):pf=f'(paired_append {q} {pf})'
    store(f'Phase4AJet{side}Groups',modules+[f'Phase4A{side}TargetLayout'],scope,
          ['open '+NS+'.Phase4AStrip.'+side,'def matrixGroups := '+append_parts(parts),
           f'theorem groups_linked : List.Forall₂ (fun g t => g.check t {lean_rev} {shift} {len(bases)} basisBank.get=true) matrixGroups targets := '+pf])
    print('target count',len(targets),'contiguous source groups',segments,'largest group mass bits',maxmass,flush=True)

def row_files(bases,orders,side,shift,peak,fast,anchor):
    scope=NS+'.Phase4AStrip.Jets.'+side
    hom=[B**i*(1+B)**(32-i) for i in range(33)]
    for k,values in zip(orders,axis_jets(bases,shift,22,orders,32,1<<192)):
        checked=f'fun i (v : Snapshot) => v.check (basisBank.get i) {k} {peak}'
        pred=checked.replace('v.check','v.fastCheck') if fast else checked
        imports=[];chunks=[]
        for start in range(0,len(bases),ROW_FILE):
            lines=[];leaves=[]
            for q in range(start,min(len(bases),start+ROW_FILE),LEAF):
                entries=[]
                for val in values[q:q+LEAF]:
                    z=sum(c*w for c,w in zip(val.coefficients,hom))
                    entries.append(f'⟨{integer(val.mass)},{integer(val.error)},{integer(z)}⟩')
                leaves.append(leaf_source(lines,f'snapshot{k}',entries,q,pred,'defaultSnapshot','Snapshot'))
            nm=f'snapshot{k}Part{start//ROW_FILE}';mod=f'Phase4AJet{side}K{k}Part{start//ROW_FILE}'
            lines.append(f'def {nm} : TableSlice ({pred}) {start} {min(len(bases)-start,ROW_FILE)} := '+tree(leaves))
            deps=[f'Phase4AJet{side}Basis']+(['Phase4AJetRecurrence'] if fast else [])
            store(mod,deps,scope,lines);chunks.append(nm);imports.append(mod)
        store(f'Phase4AJet{side}K{k}',imports,scope,[f'def snapshot{k} : TableSlice ({pred}) 0 {len(bases)} := '+tree(chunks)])
        if k in ((5,52) if side=='Gap' else (18,250,391)):
            anchor_file(side,k,shift,peak,len(bases),fast,anchor)
        print(side,'axis snapshots',k,len(values),flush=True)

def anchor_file(side,k,shift,peak,count,fast,idx):
    rev=side=='Gap'
    shard=(k-(5 if rev else 18))//10
    flag=str(rev).lower()
    cert=f'(checkedSnapshots snapshot{k})' if fast else f'snapshot{k}'
    imports=['Phase4AJetMatrixBound',f'Phase4AJet{side}Group{idx//8}',f'Phase4AJet{side}K{k}',f'Phase4A{side}Charges{shard}']
    if fast:imports.append('Phase4AJetRecurrenceSound')
    lines=['open '+NS+'.Phase4AStrip.'+side,'open '+NS+'.Phase4A'+side+'Strip',
           f'private theorem lowerWord{k} : matrixCheck matrixAxis{idx}.segments (fun i => (snapshot{k}.get i).jet (basisBank.get i) {k} {peak}) row{k} 1=true := by decide +kernel',
           f'theorem anchor{k}_lower (e : ℝ) (he : InRange 22 e) : modelValue (tagControl row{k} 1) (row{k}.controls-1) (22*e) ≤ scale {k} {peak}*groupValue {flag} axis{idx} {shift} {k} e := by',
           f'  exact matrix_projection {flag} {shift} {count} {k} {peak} axis{idx} matrixAxis{idx} basisBank.get',
           f'    (fun i => (snapshot{k}.get i).jet (basisBank.get i) {k} {peak}) row{k} 1 (by decide +kernel) matrixAxis{idx}_ok',
           '    (fun i hi => basisBank.checked i (Nat.zero_le _) (by simpa using hi))',
           f'    (fun i hi => snapshot_sound _ _ _ _ ({cert}.checked i (Nat.zero_le _) (by simpa using hi))) lowerWord{k} e he']
    store(f'Phase4AJet{side}Anchor{k}',imports,NS+'.Phase4AStrip.Jets.'+side,lines)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--static',action='store_true')
    p.add_argument('--gap',action='store_true')
    p.add_argument('--all',action='store_true')
    p.add_argument('--fast',action='store_true')
    p.add_argument('orders',nargs='*',type=int)
    a=p.parse_args()
    side,shift,peak=('Gap',4,12) if a.gap else ('Beta',20,58)
    raw=interior_square()
    poly=raw if a.gap else q_chart(raw)
    bs,ts,es,e=coefficient_table(poly,22,a.gap)
    assert len(ts)==(781 if a.gap else 210) and e==14
    if a.static:
        basis_files(bs,side,shift)
        groups_files(poly,bs,ts,es,side,a.gap,shift)
    orders=(range(5,53) if a.gap else range(18,392)) if a.all else a.orders
    if orders:row_files(bs,orders,side,shift,peak,a.fast,ts.index((-2,0,8) if a.gap else (0,0,6)))
if __name__=='__main__':main()
