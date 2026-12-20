"""Use the generated witnesses to route the canonical finite box into its verified tiles."""
import json
from collections import defaultdict
from pathlib import Path
from emit_tile_stages import SRC,write_module

BANDS=["BoxMargins18To40","BoxMargins41To108","BoxMargins109To148","BoxMargins149To198",
       "BoxMargins149To198High","BoxMargins199To279"]


def main():
    names=[];defs=[]
    for band in BANDS:
        points=json.loads((SRC/".olean_box"/(band+"_points.json")).read_text())['entries']
        by=defaultdict(list)
        for k,l,*_ in points:by[k].append(l)
        n=band.replace("BoxMargins","BoxTile")+"Cols"
        names.append(n)
        lo,hi=min(by),max(by)
        defs += [f"private def {n}Rows : Array (Array Nat) := #["]
        for k in range(lo,hi+1):
            defs += ["  #["+ ", ".join(map(str,by[k]))+"]"+("," if k<hi else "]")]
        defs += [f"def {n} (k : Nat) : Array Nat := if {lo}≤k ∧ k≤{hi} then {n}Rows[k-{lo}]?.getD #[] else #[]",""]
    write_module("BoxTileColumns",["Lean"],defs)
    route="(k=18 ∧ 13≤l ∧ l≤98) ∨ "+" ∨ ".join(f"l ∈ {n} k" for n in names)
    body=[f"def boxPointDomain (k l : Nat) : Prop := {route}",
          "instance (k l : Nat) : Decidable (boxPointDomain k l) := by unfold boxPointDomain; infer_instance","",
          "private def checkedBlock (s : Nat) := ∀ i : Fin 8, ∀ j : Fin 133,",
          "  boxMember (8*s+i.val) j.val = true → boxPointDomain (8*s+i.val) j.val",
          "private instance (s : Nat) : Decidable (checkedBlock s) := by unfold checkedBlock; infer_instance","",
          "set_option maxRecDepth 40000","set_option maxHeartbeats 0",""]
    body += [f"private theorem block{i} : checkedBlock {i} := by decide +kernel" for i in range(49)]
    body += ["","theorem box_point_domain_of_mem {k l : Nat} (h : (k,l) ∈ phase4aBoxPairs) : boxPointDomain k l := by",
             "  simp only [phase4aBoxPairs,boxDataRow,List.mem_flatMap,List.mem_map,List.mem_filter,",
             "    List.mem_range,Prod.mk.injEq] at h",
             "  obtain ⟨i,hi,j,⟨hj,hc⟩,rfl,rfl⟩ := h","  have H (s : Nat) (hs : s<49) : checkedBlock s := by",
             "    interval_cases s"]
    body += [f"    · exact block{i}" for i in range(49)]
    body += ["  have hh := H (i/8) (by omega) ⟨i%8,by omega⟩ ⟨j,hj⟩",
             "  have e : 8*(i/8)+i%8=i := by omega",
             "  simpa only [Fin.val_mk,e] using (hh (by simpa only [Fin.val_mk,e] using hc))"]
    write_module("BoxPointDomain",["BoxTileColumns","BoxFiniteData","Mathlib.Tactic.IntervalCases"],body)


if __name__=='__main__':main()
