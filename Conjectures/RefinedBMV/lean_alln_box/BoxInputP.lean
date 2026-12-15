import BoxPhysical
import BoxSparseFactors
import BoxPSlice0
import BoxPSlice1
import BoxPSlice2
import BoxPSlice3
import BoxPSlice4
import BoxPSlice5
import BoxPSlice6
import BoxPSlice7
import BoxPSlice8
import BoxPSlice9

namespace RefinedBMV.AllNCubic.Interior
open BoxExpr BoxChartFormula Finset

private theorem psplit_value (e β q : ℝ) : value e β q boxPExpr =
    value e β q boxPX * value e β q boxPM + value e β q boxPA * value e β q boxPY := by
  have plus (a b : BoxExpr) : value e β q (a+b) = value e β q a + value e β q b := rfl
  have minus (a b : BoxExpr) : value e β q (a-b) = value e β q a - value e β q b := rfl
  have times (a b : BoxExpr) : value e β q (a*b) = value e β q a * value e β q b := rfl
  have num (n : ℕ) : value e β q (OfNat.ofNat n : BoxExpr) = (n:ℝ) := by
    change ((n:ℚ):ℝ) = _; simp
  simp only [boxPExpr,pExpr,boxPX,boxPM,boxPA,boxPY,boxPva,boxPvb,boxPwb,boxPmb,
    plus,minus,times,num]
  ring


private theorem sum_slices (s : BoxTerms) (e β q : ℝ) :
    (∑ i ∈ range 10, boxTermsValue e β q (boxPSlice i s)) = boxTermsValue e β q s := by
  induction s with
  | nil => simp [boxPSlice,boxTermsValue]
  | cons a t ih =>
    let f := (a.2:ℝ)*a.1.value e β q
    have hs (i : ℕ) : boxTermsValue e β q (boxPSlice i (a::t)) =
        (if min 9 a.1.betaGap = i then f else 0) + boxTermsValue e β q (boxPSlice i t) := by
      by_cases h : min 9 a.1.betaGap = i
      · simp [boxPSlice,h,boxTermsValue] <;> rfl
      · simp [boxPSlice,h]
    simp only [hs,sum_add_distrib,ih]
    rw [sum_ite_eq]
    simp [show min 9 a.1.betaGap < 10 by omega,boxTermsValue] <;> rfl

attribute [local irreducible] boxPProducts boxInputP

theorem box_input_p (e β q : ℝ) :
    boxTermsValue e β q (boxInputP.map BoxAtom.toTerm) = value e β q boxPExpr := by
  have partialEq (i : ℕ) (hi : i ∈ range 10) :
      boxPSlice i (boxInputP.map BoxAtom.toTerm) = BoxNorm.compactTerms (boxPSlice i boxPProducts) := by
    have h := mem_range.mp hi
    interval_cases i
    · exact box_p_slice_0.symm
    · exact box_p_slice_1.symm
    · exact box_p_slice_2.symm
    · exact box_p_slice_3.symm
    · exact box_p_slice_4.symm
    · exact box_p_slice_5.symm
    · exact box_p_slice_6.symm
    · exact box_p_slice_7.symm
    · exact box_p_slice_8.symm
    · exact box_p_slice_9.symm
  rw [← sum_slices (boxInputP.map BoxAtom.toTerm) e β q]
  simp_rw [sum_congr rfl (fun i hi => congrArg (boxTermsValue e β q) (partialEq i hi))]
  simp only [box_compact_value,sum_slices,boxPProducts,box_terms_append_value,box_terms_mul_value,
    ← box_input_px,← box_input_pm,← box_input_pa,← box_input_py,box_expr_terms_value,psplit_value]

end RefinedBMV.AllNCubic.Interior
