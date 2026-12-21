import Stage8Universal.D512.Core.AxisCheck

namespace Stage8Universal.D512
open Core Basis.AxisCheck
set_option maxRecDepth 32768
set_option maxHeartbeats 0
deriving instance DecidableEq for Box

def boxAt (i j : Nat) := rootBox (xcell i) (ycell j) (flip j)
def treeAt (i j : Nat) := trees[194*i+j]?.getD (.leaf .simple)

theorem indexed_boxes :
    boxes = (List.range 18624).map (fun l => boxAt (l/194) (l%194)) := by decide +kernel

theorem zip_index {p : Box × Tree} (h : p ∈ boxes.zip trees) :
    ∃ i < 96, ∃ j < 194, p = (boxAt i j, treeAt i j) := by
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp h
  have hh := hl
  rw [List.length_zip,counts.1,counts.2.1] at hh
  have hn : l < 18624 := by omega
  refine ⟨l/194, by omega, l%194, by omega, ?_⟩
  simp only [List.zip, List.getElem_zipWith]
  have he : boxes[l]? = some (boxAt (l/194) (l%194)) := by
    rw [indexed_boxes,List.getElem?_map,List.getElem?_range hn]
    rfl
  rw [List.getElem?_eq_getElem (by rw [counts.1]; exact hn)] at he
  rw [Option.some.inj he,treeAt,Nat.div_add_mod,
    List.getElem?_eq_getElem (by rw [counts.2.1]; exact hn)]
  rfl

end Stage8Universal.D512
