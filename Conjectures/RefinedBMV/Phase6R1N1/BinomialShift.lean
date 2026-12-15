import Conjectures.RefinedBMV.Phase6R1N1.TraceSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness

-- Adapted from RefinedBMV/lean_phase5_r3/BinomialShift.lean.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase6R1N1
open Matrix NormedSpace Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}

open scoped ENNReal

theorem exp_scalar_add (c : ℝ) (H : Mat d) :
    exp (c • (1 : Mat d) + H) = Real.exp c • exp H := by
  have eq := algebraMap_exp_comm (𝔸 := Mat d) c
  rw [← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one] at eq
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left H).smul_left c), ← eq,
    smul_mul_assoc, one_mul]

theorem coeff_scalar_add (c : ℝ) (H B : Mat d) (m : ℕ) :
    coeff m (c • (1 : Mat d) + H) B = Real.exp c * coeff m H B := by
  unfold coeff
  simp_rw [add_assoc, exp_scalar_add, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  exact iteratedDeriv_const_mul_field _ _

theorem wordAvg_gen (H B : Mat d) (m : ℕ) (t : ℝ) :
    HasSum (fun k => (wordAvg k m H B).re / k.factorial * t^k)
      (coeff m (t • H) B) := by
  rw [coeff_series]
  have hs := Complex.hasSum_re (wordTerm_summable (t • H) B m).of_norm.hasSum
  have hs' : Summable (fun k => (wordAvg k m (t • H) B).re / k.factorial) := by
    simpa only [wordTerm, Complex.smul_re, smul_eq_mul, div_eq_inv_mul] using hs.summable
  refine hs'.hasSum.congr_fun fun k => ?_
  have h := wordAvg_scale k m H B t 1
  rw [one_smul, one_pow, one_mul] at h
  rw [h, Complex.smul_re, smul_eq_mul]
  ring

theorem scalar_series_of_sum {a : ℕ → ℝ} {g : ℝ → ℝ}
    (h : ∀ t, HasSum (fun k => a k * t^k) (g t)) :
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  refine ⟨⊤, le_of_eq (FormalMultilinearSeries.radius_eq_top_of_summable_norm _ ?_).symm,
    ENNReal.zero_lt_top, ?_⟩
  · intro r
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h r).summable.norm
  · intro t _
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h t

theorem scalar_series_unique {a b : ℕ → ℝ} {g : ℝ → ℝ}
    (ha : ∀ t, HasSum (fun k => a k * t^k) (g t))
    (hb : ∀ t, HasSum (fun k => b k * t^k) (g t)) : a = b :=
  FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    ((scalar_series_of_sum ha).eq_formalMultilinearSeries (scalar_series_of_sum hb))

theorem wordAvg_shift (n m : ℕ) (X B : Mat d) :
    (wordAvg n m (1 + X) B).re =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * (wordAvg k m X B).re := by
  let a := fun k => (wordAvg k m X B).re / k.factorial
  let b := fun j : ℕ => ∑ k ∈ range (j+1), a k * ((j-k).factorial : ℝ)⁻¹
  have hb (t : ℝ) : HasSum (fun j => b j * t^j) (coeff m (t • (1 + X)) B) := by
    have h₁ := wordAvg_gen X B m t
    have h₂ : HasSum (fun l : ℕ => (l.factorial : ℝ)⁻¹ * t^l) (Real.exp t) := by
      rw [Real.exp_eq_exp_ℝ]
      exact exp_series_hasSum_exp' (𝕂 := ℝ) t
    have h := hasSum_sum_range_mul_of_summable_norm h₁.summable.norm h₂.summable.norm
    rw [h₁.tsum_eq, h₂.tsum_eq, mul_comm] at h
    rw [smul_add, coeff_scalar_add]
    refine h.congr_fun fun j => ?_
    unfold b
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
    conv_lhs => rw [← Nat.add_sub_of_le hkj, pow_add]
    simp only [a, Nat.add_sub_cancel_left]
    ring
  have he := congrFun (scalar_series_unique (wordAvg_gen (1 + X) B m) hb) n
  change _ / (n.factorial : ℝ) = b n at he
  rw [div_eq_iff (by positivity)] at he
  rw [he]
  unfold b
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hkj : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have eq : (n.factorial : ℝ) = (n.choose k : ℝ) * k.factorial * (n-k).factorial :=
    by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkj).symm
  unfold a
  rw [eq]
  field_simp

end
end RefinedBMV.Phase6R1N1
