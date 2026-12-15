"""Bind the integer jets and four independently checked scalar outputs at each selected point."""
import argparse
import json
from collections import defaultdict
from emit_tile_stages import SRC,write_module


def emit(prefix,*,physical=None,columns=None):
    physical=physical or prefix
    t=prefix.replace('BoxMargins','BoxTile')
    source=physical.replace('BoxMargins','BoxTile')
    cols=(columns or prefix).replace('BoxMargins','BoxTile')+'Cols'
    manifest=json.loads((SRC/'.olean_box'/(prefix+'_points.json')).read_text())
    info=json.loads((SRC/'.olean_box'/(physical+'_planes')/'layout.json').read_text())
    K,L,d=info['betaCap'],info['qCap'],info['degree'];w=info['widths'];stride=3*d+1
    kinds=['Signed','MajorJet','LowerNorm','UpperNorm','Mass']
    a=source+'Arithmetic'
    if prefix==physical:
        write_module(a,['BoxArithmeticPoint',*[t+x+'Output' for x in kinds]],
        [f'def {a} : BoxArithmeticTile :=',f'  ⟨{K},{L},{d},'+','.join(str(w[x]) for x in kinds)+',',
         '    '+','.join(t+x+'Output' for x in kinds)+'⟩'])
    rows=defaultdict(list);entries=defaultdict(list)
    for k,l,mod,group,idx in manifest['entries']:
        rows[k].append(l);entries[k].append((l,group,idx))
    for k,ls in rows.items():
        n=t+'PointRow'+str(k)
        tags=[t+kind+'Replay'+str(k) for kind in kinds]
        signed,kept,lo,up,mass=tags
        N=len(ls)
        result=[f'def {n}Cols : Array Nat := {cols} {k}','',
                'set_option maxHeartbeats 0','set_option maxRecDepth 40000','',
                f'private theorem signedAt (i : Fin {N}) : ({signed}Payload[i.val]?.getD default).2.signCheck {d}=true := by',
                '  obtain ⟨i,hi⟩ := i','  interval_cases i',
                *(f'  · exact box_margin_entry_sign {d} {group} {group}_check {idx} (by decide +kernel)' for l,group,idx in entries[k]),'',
                f'private theorem route : ∀ i : Fin {N},',
                f'    let p := {signed}Payload[i.val]?.getD default',
                f'    let l := {n}Cols[i.val]?.getD 0',
                f'    p.1=l ∧ l≤{L} ∧',
                f'      {kept}Cols[i.val]?.getD 0=l ∧ {lo}Cols[i.val]?.getD 0=l ∧',
                f'      {up}Cols[i.val]?.getD 0=l ∧ {mass}Cols[i.val]?.getD 0=l ∧',
                f'      {up}Values[i.val]?.getD 0-{lo}Values[i.val]?.getD 0+{mass}Values[i.val]?.getD 0-{kept}Values[i.val]?.getD 0=p.2.err := by',
                '  decide +kernel','',
                f'theorem {n}_checked (i : Fin {N}) : BoxPointChecked {a} {k} ({n}Cols[i.val]?.getD 0) := by',
                f'  let p := {signed}Payload[i.val]?.getD default',f'  let l := {n}Cols[i.val]?.getD 0',
                '  obtain ⟨hr,hl,hk,hn,hu,hm,he⟩ := route i',
                f'  have S := {signed}_checked i',
                f'  refine ⟨p.2,by decide +kernel,hl,signedAt i,?_,S.2.1,S.2.2,?_⟩',
                f'  · change boxStageBlock {w["Signed"]} {stride*(L+1)} l {stride} {d} ({source}SignedOutput {k}) = _',
                '    change p.1=l at hr','    rw [←hr]; exact S.1',
                f'  · change boxLane {w["UpperNorm"]} {L+1} l ({source}UpperNormOutput {k}) -',
                f'      boxLane {w["LowerNorm"]} {L+1} l ({source}LowerNormOutput {k}) + boxLane {w["Mass"]} {L+1} l ({source}MassOutput {k}) -',
                f'      boxStagePrefixSum {w["MajorJet"]} {stride*(L+1)} l {stride} {d} ({source}MajorJetOutput {k}) ≤ p.2.err',
                '    calc',
                f'      _ = {up}Values[i.val]?.getD 0-{lo}Values[i.val]?.getD 0+{mass}Values[i.val]?.getD 0-{kept}Values[i.val]?.getD 0 := by',
                '        dsimp only [l]',f'        rw [←hu,{up}_checked i,hu,←hn,{lo}_checked i,hn,←hm,{mass}_checked i,hm,←hk,{kept}_checked i]',
                '      _ ≤ _ := he.le']
        result += ["",f"theorem {n}_member (l : Nat) (hl : l ∈ {cols} {k}) : BoxPointChecked {a} {k} l := by",
                   "  obtain ⟨i,hi,eqn⟩ := Array.mem_iff_getElem.mp hl",
                   f"  have size : ({cols} {k}).size={N} := by decide +kernel",
                   f"  have H := {n}_checked (⟨i,by omega⟩ : Fin {N})",
                   f"  simpa only [{n}Cols,Fin.val_mk,Array.getElem?_eq_getElem hi,Option.getD_some,eqn] using H"]
        scalar=t+'ScalarReplay'+str(k)
        deps=[signed,kept,scalar] if (SRC/(scalar+'.lean')).is_file() else tags
        write_module(n,["Mathlib.Tactic.IntervalCases","BoxSignedMargin","BoxTileColumns",a,*deps],result)
    lo,hi=min(rows),max(rows)
    result=[f"theorem {t}_points (k l : Nat) (h : l ∈ {cols} k) : BoxPointChecked {a} k l := by",
            f"  by_cases hk : {lo}≤k ∧ k≤{hi}","  · obtain ⟨hlo,hhi⟩ := hk","    interval_cases k"]
    for k in range(lo,hi+1):
        result += [f"    · exact {t}PointRow{k}_member l h" if k in rows else
                   f"    · have E : {cols} {k}=#[] := by decide +kernel; simp [E] at h"]
    result += [f"  · simp [{cols},hk] at h"]
    write_module(t+"Points",["Mathlib.Tactic.IntervalCases",*[t+"PointRow"+str(k) for k in rows]],result)
    print(t,len(rows),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tile');emit(p.parse_args().tile)
