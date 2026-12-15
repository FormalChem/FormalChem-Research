import BoxPhysical
import BoxPolyBounds

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset

noncomputable def boxPolyCauchy (p q : ℕ → ℕ → Polynomial ℚ) (k l : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (k+1), ∑ j ∈ range (l+1), p i j*q (k-i) (l-j)

theorem box_majorizes_cauchy {a b p q : ℕ → ℕ → Polynomial ℚ} (k l : ℕ)
    (ha : ∀ i ≤ k, ∀ j ≤ l, BoxMajorizes (a i j) (p i j))
    (hb : ∀ i ≤ k, ∀ j ≤ l, BoxMajorizes (b i j) (q i j)) :
    BoxMajorizes (boxPolyCauchy a b k l) (boxPolyCauchy p q k l) := by
  apply box_majorizes_sum; intro i hi
  apply box_majorizes_sum; intro j hj
  exact box_majorizes_mul (ha i (Nat.le_of_lt_succ (mem_range.mp hi)) j
    (Nat.le_of_lt_succ (mem_range.mp hj))) (hb _ (Nat.sub_le ..) _ (Nat.sub_le ..))

noncomputable def boxMergedMajorant (g h p q : ℕ → ℕ → Polynomial ℚ) (k l : ℕ) :
    Polynomial ℚ :=
  boxPolyCauchy (boxPolyCauchy g g) h k l + boxPolyCauchy (boxPolyCauchy p p) q k l

theorem box_merged_majorant_sound (g h p q : ℕ → ℕ → Polynomial ℚ)
    (hg : ∀ i j, BoxMajorizes (g i j) (boxGExpr.poly i j))
    (hh : ∀ i j, BoxMajorizes (h i j) (boxHExpr.poly i j))
    (hp : ∀ i j, BoxMajorizes (p i j) (boxPExpr.poly i j))
    (hq : ∀ i j, BoxMajorizes (q i j) (boxQExpr.poly i j))
    (k l : ℕ) : BoxMajorizes (boxMergedMajorant g h p q k l) (boxExactPoly k l) := by
  apply box_majorizes_sub
  · apply box_majorizes_cauchy
    · intro i _ j _
      exact box_majorizes_cauchy i j (fun a _ b _ => hg a b) (fun a _ b _ => hg a b)
    · exact fun a _ b _ => hh a b
  · apply box_majorizes_cauchy
    · intro i _ j _
      exact box_majorizes_cauchy i j (fun a _ b _ => hp a b) (fun a _ b _ => hp a b)
    · exact fun a _ b _ => hq a b

end RefinedBMV.AllNCubic.Interior
