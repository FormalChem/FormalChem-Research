import Stage8Universal.Core.AxisCheck

namespace Stage8Universal.D128
open Core Basis.AxisCheck
set_option maxRecDepth 32768
set_option maxHeartbeats 0
deriving instance DecidableEq for Box

def boxAt (i j : Nat) := rootBox (xcell i) (ycell j) (flip j)
def treeAt (i j : Nat) := trees[50*i+j]?.getD (.leaf .simple)

theorem indexed_boxes :
    boxes = (List.range 1200).map (fun l => boxAt (l/50) (l%50)) := by decide +kernel

theorem zip_index {p : Box × Tree} (h : p ∈ boxes.zip trees) :
    ∃ i < 24, ∃ j < 50, p = (boxAt i j, treeAt i j) := by
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp h
  have hh := hl
  rw [List.length_zip,counts.1,counts.2.1] at hh
  have hn : l < 1200 := by omega
  refine ⟨l/50, by omega, l%50, by omega, ?_⟩
  simp only [List.zip, List.getElem_zipWith]
  have he : boxes[l]? = some (boxAt (l/50) (l%50)) := by
    rw [indexed_boxes,List.getElem?_map,List.getElem?_range hn]
    rfl
  rw [List.getElem?_eq_getElem (by rw [counts.1]; exact hn)] at he
  rw [Option.some.inj he,treeAt,Nat.div_add_mod,
    List.getElem?_eq_getElem (by rw [counts.2.1]; exact hn)]
  rfl

end Stage8Universal.D128
