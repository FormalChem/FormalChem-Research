module

public import FormalChemResearch.RefinedBMV.TraceLimit

public section
namespace FormalChemResearch.RefinedBMV
open Matrix Filter NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
variable {d m : ℕ} {H B : Mat d}

theorem exp_psd (h : H.IsHermitian) (x : ℝ) : (exp (x • H)).PosSemidef := by
  let : NormedAlgebra ℝ (Mat d) := NormedAlgebra.restrictScalars ℝ ℂ _
  exact (h.smul (isSelfAdjoint_iff.mpr (star_trivial x))).isSelfAdjoint.exp_nonneg.posSemidef

theorem spread_exp_multiple (h : H.IsHermitian) (hm : 0 < m) {k : ℕ} (hk : 0 < k) :
    (exp (((k*m:ℕ):ℝ)⁻¹ • H)) ^ (((k*m:ℕ):ℝ)/m) = exp ((m:ℝ)⁻¹ • H) := by
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity),
    CFC.rpow_natCast _ _ (exp_psd h _).nonneg,← Matrix.exp_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  congr 2
  field_simp

theorem continuum_of_eventual (h : H.IsHermitian) (hm : 0 < m)
    (he : ∀ᶠ n : ℕ in atTop, ∀ A : Mat d, A.PosSemidef →
      ((A ^ ((n:ℝ)/m) * B)^m).trace.re ≤ average A B n m) :
    0 ≤ continuousDefect m H B := by
  rcases eq_zero_or_neZero d with rfl | hd
  · simp [continuousDefect,Matrix.trace]
  have ht : Tendsto (fun k : ℕ => k*m) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
  apply sub_nonneg.mpr
  apply ge_of_tendsto ((word_average_limit H B m).comp ht)
  filter_upwards [ht.eventually he,eventually_gt_atTop 0] with k hk hk'
  have e := hk _ (exp_psd h (((k*m:ℕ):ℝ)⁻¹))
  rw [spread_exp_multiple h hm hk'] at e
  exact e

theorem continuum_of_E (hm : 0 < m) (he : ∀ᶠ n in atTop, ConjectureE d n m)
    (h : H.IsHermitian) (hb : B.PosSemidef) : 0 ≤ continuousDefect m H B := by
  apply continuum_of_eventual h hm
  filter_upwards [he] with n hn
  exact fun A ha => hn A B ha hb

theorem rankOne_C (hm : 0 < m) (h : H.IsHermitian) (v : Fin d → ℂ) (σ : ℝ)
    (hσ : Even m ∨ 0 ≤ σ) : 0 ≤ continuousDefect m H (σ • vecMulVec v (star v)) := by
  exact continuum_of_eventual h hm
    (Eventually.of_forall fun n A ha => rankOne_E n m hm A v σ ha hσ)

end FormalChemResearch.RefinedBMV
