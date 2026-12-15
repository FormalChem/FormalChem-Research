import WordSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


theorem wordAvg_continuous (B : Mat d) (k m : ℕ) :
    Continuous (fun A : Mat d => wordAvg k m A B) := by
  apply continuous_const.mul
  apply Continuous.matrix_trace
  apply continuous_finsetSum
  intro S _
  apply continuous_list_prod (f := fun i (A : Mat d) => if i ∈ S then B else A)
  intro i _
  by_cases hi : i ∈ S
  · simpa [hi] using (continuous_const (X := Mat d) (y := B))
  · simpa [hi] using! (continuous_id (X := Mat d))

def expDifference (H : Mat d) (n : ℕ) : Mat d :=
  (n : ℝ) • (exp ((n : ℝ)⁻¹ • H) - 1)

theorem expDifference_limit (H : Mat d) :
    Tendsto (expDifference H) atTop (𝓝 H) := by
  have h := (hasDerivAt_exp_smul_const H (0 : ℝ)).tendsto_slope_zero_right
  have h' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using! h.comp h'

def sampleWeight (n k : ℕ) : ℝ :=
  (n.descFactorial k : ℝ) / (n : ℝ)^k

theorem sampleWeight_nonneg (n k : ℕ) : 0 ≤ sampleWeight n k := by
  unfold sampleWeight
  positivity

theorem sampleWeight_le_one (n k : ℕ) (hn : 0 < n) : sampleWeight n k ≤ 1 := by
  rw [sampleWeight, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.descFactorial_le_pow n k

theorem sampleWeight_limit (k : ℕ) : Tendsto (fun n => sampleWeight n k) atTop (𝓝 1) := by
  induction k with
  | zero => simp [sampleWeight]
  | succ k ih =>
    have h : Tendsto (fun n : ℕ => 1 - k * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (k : ℝ))).mul tendsto_inv_atTop_nhds_zero_nat)
    rw [← one_mul (1 : ℝ)]
    apply (h.mul ih).congr'
    filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with n hn hn'
    dsimp only [sampleWeight]
    simp only [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn, pow_succ]
    field_simp

theorem exp_rpow (H : Mat d) (hH : H.IsHermitian) (s : ℝ) :
    exp (s • H) = (exp H)^s := by
  have ha : IsSelfAdjoint H := hH
  have hs : IsSelfAdjoint (s • H) := hH.smul (IsSelfAdjoint.all _)
  rw [← CFC.real_exp_eq_normedSpace_exp hs, ← cfc_comp_const_mul s Real.exp H,
    ← CFC.real_exp_eq_normedSpace_exp ha, CFC.cfc_rpow (fun x _ => Real.exp_pos x)]
  congr 1
  funext x
  rw [mul_comm, Real.exp_mul]

theorem exp_scaled_posDef (H : Mat d) (hH : H.IsHermitian) (s : ℝ) :
    (exp (s • H)).PosDef := by
  have hs : IsSelfAdjoint (s • H) := hH.smul (IsSelfAdjoint.all _)
  exact Matrix.isStrictlyPositive_iff_posDef.mp ⟨hs.exp_nonneg, Matrix.isUnit_exp _⟩

theorem scaled_exp_log (H : Mat d) (hH : H.IsHermitian) (hn : 1 ≤ n) :
    (n : ℝ) • CFC.log (exp ((n : ℝ)⁻¹ • H)) = H := by
  have hs : IsSelfAdjoint ((n : ℝ)⁻¹ • H) := hH.smul (IsSelfAdjoint.all _)
  rw [CFC.log_exp _ hs, smul_inv_smul₀ (by exact_mod_cast (by omega : n ≠ 0))]

theorem scaled_exp_rpow (H : Mat d) (hH : H.IsHermitian) (hn : 1 ≤ n) (m : ℕ) :
    (exp ((n : ℝ)⁻¹ • H)) ^ ((n : ℝ) / m) = exp ((m : ℝ)⁻¹ • H) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← exp_rpow _ (hH.smul (IsSelfAdjoint.all _)), smul_smul, div_eq_inv_mul,
    mul_assoc, mul_inv_cancel₀ hn', mul_one]

end
end RefinedBMV.Phase5R3
