import BoxIntegerPlane
import BoxMergedBounds

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

def BoxPlaneCoeffMatches (a : BoxPolyPlane) (t : BoxIntegerTable) (K L D : ℕ) :=
  ∀ i ≤ K, ∀ l ≤ L, ∀ j ≤ D, (a i l).coeff j = (t i l j : ℚ)

def BoxPlaneEvalMatches (a : BoxPolyPlane) (t : BoxScalarTable) (K L : ℕ) :=
  ∀ i ≤ K, ∀ l ≤ L, (a i l).eval 1 = (t i l : ℚ)

private theorem product_coeff {a b : BoxPolyPlane} {s t : BoxIntegerTable} {K L D : ℕ}
    (ha : BoxPlaneCoeffMatches a s K L D) (hb : BoxPlaneCoeffMatches b t K L D) :
    BoxPlaneCoeffMatches (boxPolyCauchy a b) (boxJetProduct s t) K L D := by
  intro i hi l hl j hj
  simp only [boxPolyCauchy,boxJetProduct,finsetSum_coeff,Int.cast_sum,Int.cast_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl; intro u hu
  apply sum_congr rfl; intro v hv
  apply sum_congr rfl; intro w hw
  rw [ha _ ((Nat.le_of_lt_succ (mem_range.mp hu)).trans hi) _ ((Nat.le_of_lt_succ (mem_range.mp hv)).trans hl)
    _ ((Nat.le_of_lt_succ (mem_range.mp hw)).trans hj),
    hb _ ((Nat.sub_le ..).trans hi) _ ((Nat.sub_le ..).trans hl) _ ((Nat.sub_le ..).trans hj)]

theorem box_triple_coeff_matches {a b : BoxPolyPlane} {s t : BoxIntegerTable} {K L D : ℕ}
    (ha : BoxPlaneCoeffMatches a s K L D) (hb : BoxPlaneCoeffMatches b t K L D) :
    BoxPlaneCoeffMatches (boxTriplePlane a b) (boxJetTriple s t) K L D :=
  product_coeff (product_coeff ha ha) hb

private theorem product_eval {a b : BoxPolyPlane} {s t : BoxScalarTable} {K L : ℕ}
    (ha : BoxPlaneEvalMatches a s K L) (hb : BoxPlaneEvalMatches b t K L) :
    BoxPlaneEvalMatches (boxPolyCauchy a b) (boxScalarProduct s t) K L := by
  intro i hi l hl
  simp only [boxPolyCauchy,boxScalarProduct,eval_finsetSum,eval_mul,Int.cast_sum,Int.cast_mul]
  apply sum_congr rfl; intro u hu
  apply sum_congr rfl; intro v hv
  rw [ha _ ((Nat.le_of_lt_succ (mem_range.mp hu)).trans hi) _ ((Nat.le_of_lt_succ (mem_range.mp hv)).trans hl),
    hb _ ((Nat.sub_le ..).trans hi) _ ((Nat.sub_le ..).trans hl)]

theorem box_triple_eval_matches {a b : BoxPolyPlane} {s t : BoxScalarTable} {K L : ℕ}
    (ha : BoxPlaneEvalMatches a s K L) (hb : BoxPlaneEvalMatches b t K L) :
    BoxPlaneEvalMatches (boxTriplePlane a b) (boxScalarTriple s t) K L :=
  product_eval (product_eval ha ha) hb

def BoxPlaneMassBound (a : BoxPolyPlane) (s : BoxScalarTable) (K L : ℕ) :=
  ∀ i ≤ K, ∀ j ≤ L, 0 ≤ (a i j).eval 1 ∧ (a i j).eval 1 ≤ (s i j : ℚ)

private theorem product_bound {a b : BoxPolyPlane} {s t : BoxScalarTable} {K L : ℕ}
    (ha : BoxPlaneMassBound a s K L) (hb : BoxPlaneMassBound b t K L) :
    BoxPlaneMassBound (boxPolyCauchy a b) (boxScalarProduct s t) K L := by
  intro i hi j hj
  simp only [boxPolyCauchy,boxScalarProduct,eval_finsetSum,eval_mul,Int.cast_sum,Int.cast_mul]
  constructor
  · apply sum_nonneg; intro u hu; apply sum_nonneg; intro v hv
    exact mul_nonneg (ha _ ((Nat.le_of_lt_succ (mem_range.mp hu)).trans hi) _
      ((Nat.le_of_lt_succ (mem_range.mp hv)).trans hj)).1
      (hb _ ((Nat.sub_le ..).trans hi) _ ((Nat.sub_le ..).trans hj)).1
  · apply sum_le_sum; intro u hu; apply sum_le_sum; intro v hv
    have h := ha _ ((Nat.le_of_lt_succ (mem_range.mp hu)).trans hi) _
      ((Nat.le_of_lt_succ (mem_range.mp hv)).trans hj)
    have h' := hb (i-u) ((Nat.sub_le i u).trans hi) (j-v) ((Nat.sub_le j v).trans hj)
    exact mul_le_mul h.2 h'.2 h'.1 (h.1.trans h.2)

theorem box_triple_mass_bound {a b : BoxPolyPlane} {s t : BoxScalarTable} {K L : ℕ}
    (ha : BoxPlaneMassBound a s K L) (hb : BoxPlaneMassBound b t K L) :
    BoxPlaneMassBound (boxTriplePlane a b) (boxScalarTriple s t) K L :=
  product_bound (product_bound ha ha) hb

end
end RefinedBMV.AllNCubic.Interior
