import BoxJetRows
import BoxMajorRows

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

theorem box_horner_sum (b : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    boxHorner b n f = ∑ i ∈ range n, f i*b^i := by
  induction n generalizing f with
  | zero => simp [boxHorner]
  | succ n ih =>
    rw [boxHorner,List.range_succ_eq_map,List.foldr_cons,List.foldr_map]
    change f 0 + b * boxHorner b n (fun i => f (i+1)) = _
    rw [ih,sum_range_succ',mul_sum]
    simp only [pow_zero,mul_one,pow_succ]
    rw [add_comm (f 0)]
    congr 1
    apply sum_congr rfl; intro i _; ring

theorem box_integer_outer_eval (b : ℤ) (stride kb d k : ℕ) (s : BoxIntegerTable) :
    boxOuterEval stride b (boxIntegerOuter d kb s k) =
      boxHorner (b^stride) (kb+1) (fun l => boxHorner b (d+1) (s k l)) := by
  simp [boxOuterEval,boxIntegerOuter,boxColumnPoly,boxIntPrefix,
    eval_finsetSum,box_horner_sum]

private theorem jet_flat (s : BoxIntegerTable) (k d lb stride : ℕ) :
    boxFlatten stride (boxIntegerOuter d lb s k) =
      boxPackQ stride lb (fun i => boxIntPrefix d (s k i)) := by
  simp [boxFlatten,boxIntegerOuter,boxPackQ,boxColumnPoly,eval_finsetSum,pow_mul]

theorem box_integer_outer_mass (stride d lb : ℕ) (t : BoxIntegerTable) (k : ℕ) :
    boxMassPoly (boxFlatten stride (boxIntegerOuter d lb t k)) ≤
      ∑ l ∈ range (lb+1), ∑ j ∈ range (d+1), |t k l j| := by
  let a := boxFlatten stride (boxIntegerOuter d lb t k)
  let m := boxFlatten stride (boxIntegerOuter d lb (fun i l j => |t i l j|) k)
  have H : BoxMajorizes m a := by
    dsimp only [a,m]; rw [jet_flat,jet_flat]
    apply box_majorizes_sum; intro i _
    apply box_majorizes_mul _ (box_majorizes_X_pow _)
    intro j
    by_cases hj : j≤d <;> simp [box_int_prefix_coeff,hj]
  apply (box_majorant_bounds_prefix_mass H a.natDegree).trans_eq
  simp [m,jet_flat,boxPackQ,boxIntPrefix,eval_finsetSum]

theorem box_signed_plane_input (c : BoxSeedLayout) (s : List BoxAtom) (k : ℕ)
    (hw : 0 < c.sourceWidth) (hr : c.degree < c.sourceStride)
    (hd : ∀ a ∈ s, 2*c.degree+a.epsDegree < c.sourceStride)
    (hm : c.groupMass s k < c.sourceBase/2) :
    c.makeRow s k = boxOuterEval c.jetStride ((1 <<< c.jetWidth:ℕ):ℤ)
      (boxIntegerOuter c.degree c.qCap (boxSeed s c.betaCap c.qCap c.precision) k) := by
  rw [box_integer_outer_eval]
  exact box_make_row_sound c s k hw hr hd hm

theorem box_major_plane_input (c : BoxSeedLayout) (s : List BoxAtom) (k : ℕ)
    (hw : 0 < c.sourceWidth) (hr : c.degree < c.sourceStride)
    (hd : ∀ a ∈ s.map BoxAtom.majorSigned, 2*c.degree+a.epsDegree < c.sourceStride)
    (hm : c.groupMass (s.map BoxAtom.majorSigned) k < c.sourceBase/2) :
    c.makeMajorRow s k = boxOuterEval c.jetStride ((1 <<< c.jetWidth:ℕ):ℤ)
      (boxIntegerOuter c.degree c.qCap (boxMajorSeed s c.betaCap c.qCap c.precision) k) := by
  rw [box_integer_outer_eval]
  exact box_make_major_row_sound c s k hw hr hd hm

end
end RefinedBMV.AllNCubic.Interior
