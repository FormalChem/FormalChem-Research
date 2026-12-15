import BoxLeading18Dispatch
import BoxTile18To40Proof

namespace RefinedBMV.AllNCubic.Interior
open Finset

theorem box_low_rows_nonneg {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ) * uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    (k l : ℕ) (h : (k = 18 ∧ 13 ≤ l ∧ l ≤ 98) ∨ l ∈ BoxTile18To40Cols k)
    (e : ℝ) (he : InRange 22 e) : 0 ≤ coeff univ term 20 4 k l e := by
  rcases h with ⟨rfl, hlo, hhi⟩ | h
  · exact box_leading18_nonneg term hrep l hlo hhi e he
  · exact BoxTile18To40_nonneg term hrep k l h e he

end RefinedBMV.AllNCubic.Interior
