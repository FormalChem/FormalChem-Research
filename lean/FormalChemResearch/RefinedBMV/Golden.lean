module

public import FormalChemResearch.RefinedBMV.Doubling
public import FormalChemResearch.RefinedBMV.Continuum

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix NormedSpace Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology
noncomputable section
variable {d m n : ℕ} {H K : Mat d}

def productTrace (H K : Mat d) (n : ℕ) : ℝ :=
  ((exp ((n:ℝ)⁻¹ • H) * exp ((n:ℝ)⁻¹ • K))^n).trace.re

theorem lie_trotter (H K : Mat d) :
    Tendsto (productTrace H K) atTop (𝓝 (exp (H+K)).trace.re) := by
  rcases eq_zero_or_neZero d with rfl | hd
  · unfold productTrace; simp [Matrix.trace]
  let : NormedAlgebra ℝ (Mat d) := NormedAlgebra.restrictScalars ℝ ℂ _
  have h : HasDerivAt (fun t : ℝ => exp (t • H)*exp (t • K)) (H+K) 0 := by
    simpa [Pi.mul_def] using (hasDerivAt_exp_smul_const H (0:ℝ)).mul
      (hasDerivAt_exp_smul_const K (0:ℝ))
  have hc : Continuous (fun X : Mat d => X.trace.re) := by fun_prop
  exact (hc.tendsto _).comp (euler_product h (by simp))

private theorem square_half (H : Mat d) (n : ℕ) :
    exp (((2*n:ℕ):ℝ)⁻¹ • H)^2 = exp ((n:ℝ)⁻¹ • H) := by
  rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [_root_.mul_inv_rev,← mul_assoc,mul_comm (2:ℝ),mul_assoc, mul_inv_cancel₀ (by norm_num),mul_one]

theorem productTrace_double (h : H.IsHermitian) (k : K.IsHermitian) (n : ℕ) :
    productTrace H K (2*n) ≤ productTrace H K n := by
  have e := trace_double (exp_psd h (((2*n:ℕ):ℝ)⁻¹)) (exp_psd k (((2*n:ℕ):ℝ)⁻¹)) n
  rw [square_half,square_half] at e
  exact e

theorem golden_thompson (h : H.IsHermitian) (k : K.IsHermitian) (hm : 0 < m) :
    (exp (H+K)).trace.re ≤ productTrace H K m := by
  have ht : Tendsto (fun i : ℕ => 2^i*m) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right (2^i) hm)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  apply le_of_tendsto ((lie_trotter H K).comp ht)
  apply Eventually.of_forall
  intro i
  change productTrace H K (2^i*m) ≤ _
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact (productTrace_double h k _).trans ih

theorem exp_rational (h : H.IsHermitian) (n : ℕ) (hm : 0 < m) :
    exp H ^ ((n:ℝ)/m) = exp (((n:ℝ)/m) • H) := by
  have hp : 0 ≤ exp H := by simpa using (exp_psd h 1).nonneg
  have he : exp H ^ n = exp (((n:ℝ)/m) • H) ^ m := by
    rw [← Matrix.exp_nsmul,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_div_cancel₀ _ (by positivity)]
  have hr := congrArg (fun X : Mat d => X^(1/(m:ℝ))) he
  rw [← CFC.rpow_natCast _ n hp,← CFC.rpow_natCast _ m (exp_psd h _).nonneg,
    CFC.rpow_rpow_of_exponent_nonneg _ _ _ (by positivity) (by positivity) hp,
    CFC.rpow_rpow_of_exponent_nonneg _ _ _ (by positivity) (by positivity) (exp_psd h _).nonneg,
    mul_div_cancel₀ _ (by positivity),CFC.rpow_one _ (exp_psd h _).nonneg,
    ← mul_div_assoc,mul_one] at hr
  exact hr

theorem conjectureL_of_E (hm : 0 < m) (he : ConjectureE d n m) : ConjectureL d n m := by
  intro A B ha hb
  have h := golden_thompson (H := n • A) (K := m • B)
    (by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact ha.smul (isSelfAdjoint_iff.mpr (star_trivial _)))
    (by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact hb.smul (isSelfAdjoint_iff.mpr (star_trivial _))) hm
  refine h.trans ?_
  have e := he (exp A) (exp B) (by simpa using exp_psd ha 1) (by simpa using exp_psd hb 1)
  rw [exp_rational ha n hm] at e
  rw [productTrace,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    smul_smul,inv_mul_cancel₀ (by positivity),one_smul,inv_mul_eq_div]
  exact e

end
end FormalChemResearch.RefinedBMV
