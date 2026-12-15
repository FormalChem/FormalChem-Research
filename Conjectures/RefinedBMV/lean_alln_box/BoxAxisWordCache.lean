import BoxFastSourceData

namespace RefinedBMV.AllNCubic.Interior
open Finset

structure BoxWholeBetaWord (cap : ℕ) (b : ℤ) where
  label : BoxQLabel
  values : Array ℤ
  correct : ∀ k : Fin (cap+1), label.whole cap k.val b = values[k.val]?.getD 0

structure BoxWholeQWord (cap stride : ℕ) (b : ℤ) where
  label : BoxQLabel
  value : ℤ
  correct : label.wholeQ cap stride b=value

structure BoxWholeRowLookup {s} (S : BoxIndexedSource s) (kb lb stride : ℕ) (b : ℤ) where
  beta : ℕ → BoxWholeBetaWord kb b
  q : ℕ → BoxWholeQWord lb stride b
  labels : ∀ a ∈ S.terms, (beta a.beta).label=S.beta a.beta ∧ (q a.q).label=S.q a.q

def BoxWholeRowLookup.row {s S kb lb stride b} (D : @BoxWholeRowLookup s S kb lb stride b) (k : ℕ) :=
  boxSparseDot S.terms (fun a => a.weight*b^a.eps*(D.beta a.beta).values[k]?.getD 0) (fun j => (D.q j).value)

private theorem dot_eq (as : List BoxAxisIndex) (f : BoxAxisIndex → ℤ) (q : ℕ → ℤ) :
    boxSparseDot as f q = (as.map fun a => f a*q a.q).sum := by
  rw [←box_grouped_sum_eq as BoxAxisIndex.q f q]
  apply sum_congr rfl; intro j _
  dsimp only
  split <;> simp_all

theorem box_whole_cached {s S kb lb stride b} (D : @BoxWholeRowLookup s S kb lb stride b) (k : Fin (kb+1)) :
    S.wholeRow b kb lb stride k.val = D.row k.val := by
  rw [BoxIndexedSource.wholeRow,BoxWholeRowLookup.row,dot_eq,dot_eq]
  apply congrArg List.sum
  apply List.map_congr_left; intro a ha
  have z := D.labels a ha
  rw [←z.1,←z.2,(D.beta a.beta).correct k,(D.q a.q).correct]

def boxShiftHorner (bits n : ℕ) (f : ℕ → ℤ) : ℤ :=
  (List.range n).foldr (fun i z => f i+(z <<< bits)) 0

end RefinedBMV.AllNCubic.Interior
