import BoxTileColumns
import BoxFiniteData
import Mathlib.Tactic.IntervalCases

namespace RefinedBMV.AllNCubic.Interior

def boxPointDomain (k l : Nat) : Prop := (k=18 ∧ 13≤l ∧ l≤98) ∨ l ∈ BoxTile18To40Cols k ∨ l ∈ BoxTile41To108Cols k ∨ l ∈ BoxTile109To148Cols k ∨ l ∈ BoxTile149To198Cols k ∨ l ∈ BoxTile149To198HighCols k ∨ l ∈ BoxTile199To279Cols k
instance (k l : Nat) : Decidable (boxPointDomain k l) := by unfold boxPointDomain; infer_instance

private def checkedBlock (s : Nat) := ∀ i : Fin 8, ∀ j : Fin 133,
  boxMember (8*s+i.val) j.val = true → boxPointDomain (8*s+i.val) j.val
private instance (s : Nat) : Decidable (checkedBlock s) := by unfold checkedBlock; infer_instance

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem block0 : checkedBlock 0 := by decide +kernel
private theorem block1 : checkedBlock 1 := by decide +kernel
private theorem block2 : checkedBlock 2 := by decide +kernel
private theorem block3 : checkedBlock 3 := by decide +kernel
private theorem block4 : checkedBlock 4 := by decide +kernel
private theorem block5 : checkedBlock 5 := by decide +kernel
private theorem block6 : checkedBlock 6 := by decide +kernel
private theorem block7 : checkedBlock 7 := by decide +kernel
private theorem block8 : checkedBlock 8 := by decide +kernel
private theorem block9 : checkedBlock 9 := by decide +kernel
private theorem block10 : checkedBlock 10 := by decide +kernel
private theorem block11 : checkedBlock 11 := by decide +kernel
private theorem block12 : checkedBlock 12 := by decide +kernel
private theorem block13 : checkedBlock 13 := by decide +kernel
private theorem block14 : checkedBlock 14 := by decide +kernel
private theorem block15 : checkedBlock 15 := by decide +kernel
private theorem block16 : checkedBlock 16 := by decide +kernel
private theorem block17 : checkedBlock 17 := by decide +kernel
private theorem block18 : checkedBlock 18 := by decide +kernel
private theorem block19 : checkedBlock 19 := by decide +kernel
private theorem block20 : checkedBlock 20 := by decide +kernel
private theorem block21 : checkedBlock 21 := by decide +kernel
private theorem block22 : checkedBlock 22 := by decide +kernel
private theorem block23 : checkedBlock 23 := by decide +kernel
private theorem block24 : checkedBlock 24 := by decide +kernel
private theorem block25 : checkedBlock 25 := by decide +kernel
private theorem block26 : checkedBlock 26 := by decide +kernel
private theorem block27 : checkedBlock 27 := by decide +kernel
private theorem block28 : checkedBlock 28 := by decide +kernel
private theorem block29 : checkedBlock 29 := by decide +kernel
private theorem block30 : checkedBlock 30 := by decide +kernel
private theorem block31 : checkedBlock 31 := by decide +kernel
private theorem block32 : checkedBlock 32 := by decide +kernel
private theorem block33 : checkedBlock 33 := by decide +kernel
private theorem block34 : checkedBlock 34 := by decide +kernel
private theorem block35 : checkedBlock 35 := by decide +kernel
private theorem block36 : checkedBlock 36 := by decide +kernel
private theorem block37 : checkedBlock 37 := by decide +kernel
private theorem block38 : checkedBlock 38 := by decide +kernel
private theorem block39 : checkedBlock 39 := by decide +kernel
private theorem block40 : checkedBlock 40 := by decide +kernel
private theorem block41 : checkedBlock 41 := by decide +kernel
private theorem block42 : checkedBlock 42 := by decide +kernel
private theorem block43 : checkedBlock 43 := by decide +kernel
private theorem block44 : checkedBlock 44 := by decide +kernel
private theorem block45 : checkedBlock 45 := by decide +kernel
private theorem block46 : checkedBlock 46 := by decide +kernel
private theorem block47 : checkedBlock 47 := by decide +kernel
private theorem block48 : checkedBlock 48 := by decide +kernel

theorem box_point_domain_of_mem {k l : Nat} (h : (k,l) ∈ phase4aBoxPairs) : boxPointDomain k l := by
  simp only [phase4aBoxPairs,boxDataRow,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_range,Prod.mk.injEq] at h
  obtain ⟨i,hi,j,⟨hj,hc⟩,rfl,rfl⟩ := h
  have H (s : Nat) (hs : s<49) : checkedBlock s := by
    interval_cases s
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
    · exact block16
    · exact block17
    · exact block18
    · exact block19
    · exact block20
    · exact block21
    · exact block22
    · exact block23
    · exact block24
    · exact block25
    · exact block26
    · exact block27
    · exact block28
    · exact block29
    · exact block30
    · exact block31
    · exact block32
    · exact block33
    · exact block34
    · exact block35
    · exact block36
    · exact block37
    · exact block38
    · exact block39
    · exact block40
    · exact block41
    · exact block42
    · exact block43
    · exact block44
    · exact block45
    · exact block46
    · exact block47
    · exact block48
  have hh := H (i/8) (by omega) ⟨i%8,by omega⟩ ⟨j,hj⟩
  have e : 8*(i/8)+i%8=i := by omega
  simpa only [Fin.val_mk,e] using (hh (by simpa only [Fin.val_mk,e] using hc))

end RefinedBMV.AllNCubic.Interior
