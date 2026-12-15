import Conjectures.RefinedBMV.Phase6QmALT.Boundary

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase6QmALT
open scoped Matrix ComplexOrder MatrixOrder
open Matrix
noncomputable section
variable {d m : ℕ}

private lemma weighted_bound (w b : Fin d → ℂ) (T S : Mat d) (c : Fin d → ℝ)
    (hb : ∀ j, ‖b j‖ ≤ 1) (ht : ∀ i, ∑ j, ‖T i j‖ ^ 2 ≤ c i)
    (hs : ∀ i, ∑ j, ‖S j i‖ ^ 2 ≤ c i) :
    ‖∑ i, ∑ j, w i * (b j * T i j * S j i)‖ ≤ ∑ i, ‖w i‖ * c i := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.mul_sum, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  have h : ∑ j, ‖b j * T i j * S j i‖ ≤
      ∑ j, (‖T i j‖ ^ 2 + ‖S j i‖ ^ 2) / 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (hb j)) (norm_nonneg _)).trans
      (by nlinarith [sq_nonneg (‖T i j‖ - ‖S j i‖)])
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  linarith [ht i, hs i]

private lemma weighted_bound_col (w b : Fin d → ℂ) (T S : Mat d) (c : Fin d → ℝ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (ht : ∀ j, ∑ i, ‖T i j‖ ^ 2 ≤ c j)
    (hs : ∀ j, ∑ i, ‖S j i‖ ^ 2 ≤ c j) :
    ‖∑ i, ∑ j, w i * (b j * T i j * S j i)‖ ≤ ∑ j, ‖b j‖ * c j := by
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq (congrArg norm ?_)) (weighted_bound b w S T c hw hs ht)
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private def interpolant (m : ℕ) (U V W : Uni d) (x b p : Fin d → ℝ) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, signedPower (x i) (m - z) * (signedPower (b j) z *
    betweenBases U V (path W p z) i j * betweenBases V U (path W p z) j i)

private lemma interpolant_strip (U V W : Uni d) (x b p : Fin d → ℝ) :
    StripFunction m (interpolant m U V W x b p) :=
  StripFunction.sum fun i => StripFunction.sum fun j =>
    (signed_strip (x i)).reflect.mul (((signed_strip (b j)).mul (between_strip U V W p i j)).mul
      (between_strip V U W p j i))

private lemma left_bound (hm : 1 ≤ m) (U V W : Uni d) (x b p : Fin d → ℝ)
    (z : ℂ) (hz : z.re = 0) :
    ‖interpolant m U V W x b p z‖ ≤ ∑ i, |x i| ^ m := by
  have h : (m - z : ℂ).re = m := by simp [hz]
  have hnorm (i : Fin d) := norm_magnitude_zero (p i) hz
  have he := weighted_bound (fun i => signedPower (x i) (m - z)) (fun j => signedPower (b j) z)
    (betweenBases U V (path W p z)) (betweenBases V U (path W p z)) (fun _ => 1)
    (fun j => by rw [norm_signed]; exact norm_magnitude_zero _ hz)
    (fun i => by rw [row_sq, path, spectral_norm]; exact diagonal_bound U W _ hnorm i)
    (fun i => by rw [col_sq, path, spectral_norm']; exact diagonal_bound U W _ hnorm i)
  simpa only [interpolant, norm_signed, norm_magnitude_nat _ h hm, mul_one] using he

private lemma right_bound (hm : 1 ≤ m) {P : Mat d} (hP : P.PosSemidef) (U V : Uni d)
    (x b : Fin d → ℝ) (z : ℂ) (hz : z.re = m) :
    ‖interpolant m U V hP.1.eigenvectorUnitary x b hP.1.eigenvalues z‖ ≤
      ∑ j, |b j| ^ m * (inBasis V (P ^ (2 * m)) j j).re := by
  let Y := path hP.1.eigenvectorUnitary hP.1.eigenvalues z
  have h : (m - z : ℂ).re = 0 := by simp [hz]
  have he := weighted_bound_col (fun i => signedPower (x i) (m - z)) (fun j => signedPower (b j) z)
    (betweenBases U V Y) (betweenBases V U Y) (fun j => (inBasis V (P ^ (2 * m)) j j).re)
    (fun i => by rw [norm_signed]; exact norm_magnitude_zero _ h)
    (fun j => by unfold Y; rw [col_sq, path, spectral_norm', path_boundary hP hz hm])
    (fun j => by unfold Y; rw [row_sq, path, spectral_norm, path_boundary hP hz hm])
  simp only [norm_signed, norm_magnitude_nat _ hz hm] at he
  exact he

private lemma at_one (hm : 1 ≤ m) {P B : Mat d} (hP : P.PosSemidef) (hB : B.IsHermitian)
    (hX : (P * B * P).IsHermitian) :
    ‖interpolant m hX.eigenvectorUnitary hB.eigenvectorUnitary hP.1.eigenvectorUnitary
      hX.eigenvalues hB.eigenvalues hP.1.eigenvalues 1‖ = ∑ i, |hX.eigenvalues i| ^ m := by
  unfold interpolant
  simp_rw [path_one hP, signed_one, ← Finset.mul_sum, between_diag, decompose hB,
    diagonalize hX, diagonal_apply_eq, signed_weight _ hm]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun i _ => by positivity

theorem trace_sandwich_le (hm : 1 ≤ m) {P B : Mat d} (hP : P.PosSemidef)
    (hB : B.IsHermitian) (h : Even m ∨ B.PosSemidef) :
    ((P * B * P) ^ m).trace.re ≤ (P ^ (2 * m) * B ^ m).trace.re := by
  have hX : (P * B * P).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, hP.1.eq, hB.eq, Matrix.mul_assoc]
  let U := hX.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W := hP.1.eigenvectorUnitary
  have hr := right_bound hm hP U V hX.eigenvalues hB.eigenvalues
  have hR := (norm_nonneg _).trans (hr m (Complex.natCast_re m))
  have hi := (interpolant_strip U V W hX.eigenvalues hB.eigenvalues hP.1.eigenvalues).interpolate
    hm hR (at_one hm hP hB hX) (left_bound hm _ _ _ _ _ _) hr
  refine le_trans ?_ (hi.trans (le_of_eq ?_))
  · rw [trace_pow hX, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re, ← abs_pow]
    exact le_abs_self _
  · rw [← trace_inBasis V, map_mul, map_pow _ B, show inBasis V B = _ from diagonalize hB,
      diagonal_pow, trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : |hB.eigenvalues i| ^ m = hB.eigenvalues i ^ m := by
      rcases h with he | hp
      · exact he.pow_abs _
      · rw [abs_of_nonneg (hp.eigenvalues_nonneg i)]
    rw [he, diag_apply, Matrix.mul_diagonal, Pi.pow_apply, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero, mul_comm]

lemma root_pow (hm : 1 ≤ m) {A : Mat d} (ha : A.PosSemidef) :
    (A ^ (1 / (m : ℝ))) ^ m = A := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← CFC.rpow_natCast _ _ CFC.rpow_nonneg, CFC.rpow_rpow_of_exponent_nonneg _ _ _
    (by positivity) hp.le ha.nonneg, div_mul_cancel₀ _ hp.ne', CFC.rpow_one A ha.nonneg]

theorem arakiLiebThirring (hm : 1 ≤ m) {P Q : Mat d} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) :
    ((P ^ (1 / (m : ℝ)) * Q * P ^ (1 / (m : ℝ))) ^ m).trace.re ≤
      (P ^ 2 * Q ^ m).trace.re := by
  have h := trace_sandwich_le hm
    (show (P ^ (1 / (m : ℝ))).PosSemidef from nonneg_iff_posSemidef.mp CFC.rpow_nonneg)
    hQ.1 (.inr hQ)
  rwa [Nat.mul_comm, pow_mul, root_pow hm hP] at h

theorem trace_root_mul_pow_le (hm : 1 ≤ m) {A B : Mat d} (ha : A.PosSemidef)
    (hb : B.IsHermitian) (h : Even m ∨ B.PosSemidef) :
    ((A ^ (1 / (m : ℝ)) * B) ^ m).trace.re ≤ (A * B ^ m).trace.re := by
  let X := A ^ (1 / (m : ℝ))
  have hs := trace_sandwich_le hm (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)) hb h
  have hx : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X CFC.rpow_nonneg
  rw [trace_mul_pow_comm (_ * B), ← Matrix.mul_assoc, hx, pow_mul, sq, hx] at hs
  exact hs.trans_eq (by rw [show X ^ m = A from root_pow hm ha])

end
end RefinedBMV.Phase6QmALT
