module

public import FormalChemResearch.UniversalIonization.Enclosure

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization.Certificate

/-- Include both endpoints, so joining certificates cannot omit a gap. -/
def block (d : Data) (last l : ℚ) : List ℚ → Bool
  | [] => decide (l = last)
  | r :: rs =>
    let loss := d.curvature * (r-l)^2/8
    decide (l ≤ r ∧ loss ≤ (box d l).lo ∧ loss ≤ (box d r).lo) && block d last r rs

theorem join {d : Data} {a b : ℚ} {xs ys : List ℚ} (h : block d b a xs = true)
    (k : check d b ys = true) : check d a (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
    simp [block] at h
    simpa [h]
  | cons r rs ih =>
    simp only [block, Bool.and_eq_true] at h
    rw [List.cons_append, check, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

end UniversalIonization.Certificate
