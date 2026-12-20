import Phase4APartitionSound
import Phase4AGeometricValue
import Phase4AApplySlices
namespace RefinedBMV.AllNCubic.Interior.LowOrders
open Finset Phase4AKronecker
noncomputable section

structure Slice where
  start : Nat
  count : Nat
  packet : Packet

def Slice.Correct (v : Slice) : Prop := ∀ e β q : ℝ, 0<e →
  rangeValue e β q v.start v.count = (v.packet.cells.map fun c => c.term.value e β q).sum

def adjacent : Nat → List Slice → Bool
  | _,[] => true
  | s,b::bs => b.start == s && adjacent (s+b.count) bs

def sliceCells (xs : List Slice) := xs.flatMap fun x => x.packet.cells

theorem sum_slices (xs : List Slice) (s : Nat) (e β q : ℝ) (he : 0<e)
    (valid : ∀ b ∈ xs,b.Correct) (order : adjacent s xs=true) :
    rangeValue e β q s ((xs.map Slice.count).sum) = ((sliceCells xs).map fun c => c.term.value e β q).sum := by
  induction xs generalizing s with
  | nil => simp [rangeValue,phase4aSpanWords,sliceCells]
  | cons x xs ih =>
    obtain ⟨same,rest⟩ := Bool.and_eq_true_iff.mp order
    have hs : x.start=s := eq_of_beq same
    change rangeValue e β q s (x.count+(xs.map Slice.count).sum) =
      ((x.packet.cells++sliceCells xs).map fun c => c.term.value e β q).sum
    rw [rangeValue_add,List.map_append,List.sum_append,
      ih (s+x.count) (fun b hb => valid b (by simp [hb])) rest,← hs,valid x (by simp) e β q he]

private theorem finite_list (xs : List Cell) (f : Cell → ℝ) :
    (∑ i : Fin xs.length, f xs[i.val]) = (xs.map f).sum := by
  rw [← List.sum_ofFn,List.ofFn_getElem_eq_map xs f]

theorem vanish_assembled (slices : List Slice) (cols : List Column) (rows : List Row)
    (size : (slices.map Slice.count).sum=149732) (order : adjacent 0 slices=true) (numCols : cols.length=85)
    (vs : ∀ b ∈ slices, b.Correct) (vc : ∀ c ∈ cols,c.Checked) (vr : ∀ r ∈ rows,r.Checked)
    (physical : (sliceCells slices).Perm (columnCells cols))
    (swap : (columnCells cols).Perm (rowCells rows))
    (corner : ∀ i : Fin 8, ∀ l : Fin 13, 5≤l.val → 18+i.val+l.val<31 → middleSum cols i.val l.val=0)
    (words : Phase4ACheckedWords) (e : ℝ) (he : InRange 22 e) (k l : Nat)
    (h : k<18 ∨ l<5 ∨ k+l<31) : coeff univ phase4aTerm 20 4 k l e=0 := by
  let xs := columnCells cols
  let v (i : Fin xs.length) := xs[i.val].term
  have rep (β q : ℝ) : ∑ i, (phase4aTerm i).value e β q = ∑ j, (v j).value e β q := by
    rw [← rangeValue_total words,← size,sum_slices slices 0 e β q he.1 vs order]
    exact ((physical.map (fun c => c.term.value e β q)).sum_eq).trans
      (finite_list xs (fun c => c.term.value e β q)).symm
  rw [coeff_eq_of_values univ phase4aTerm univ v e he.1 rep]
  change ∑ i : Fin xs.length, xs[i.val].term.moment 20 4 k l e = 0
  rw [finite_list xs (fun c => c.term.moment 20 4 k l e)]
  exact partition_vanish cols rows numCols vc vr swap corner e he.1 k l h

end
end RefinedBMV.AllNCubic.Interior.LowOrders
