import SpecDefeq
import LocalTheorem

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

private theorem localL_of_localE {d n m : ℕ} (hm : 1 ≤ m) (h : LocalE d n m) :
    LocalL d n m := by
  intro α β hα hβ hw
  have ha : IsSelfAdjoint α := hα
  have hb : IsSelfAdjoint β := hβ
  have hstep := RefinedBMV.trace_exp_add_le_trace_pow ((n : ℂ) • α) ((m : ℂ) • β)
    (hα.smul (by simp [IsSelfAdjoint])) (hβ.smul (by simp [IsSelfAdjoint])) m hm
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : ((m : ℂ)⁻¹ * n) • α = ((n : ℝ) / m) • α := by
    rw [← algebraMap_smul ℂ ((n : ℝ) / m) α]
    congr 1
    simp [div_eq_inv_mul]
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hm', one_smul, hn, exp_rpow α hα] at hstep
  refine hstep.trans (h _ _ ?_ (Matrix.nonneg_iff_posSemidef.mp hb.exp_nonneg) ?_)
  · exact Matrix.isStrictlyPositive_iff_posDef.mp ⟨ha.exp_nonneg, Matrix.isUnit_exp α⟩
  · rwa [CFC.log_exp α ha]

theorem localBound_all_m (d n m : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) : LocalBound d n m :=
  local_bound hn hm

theorem localE_all_m (d n m : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) : LocalE d n m :=
  localE_of_bound (localBound_all_m d n m hm hn)

theorem localL_all_m (d n m : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) : LocalL d n m :=
  localL_of_localE (by omega) (localE_all_m d n m hm hn)

theorem localC_all_m (d m : ℕ) (hm : 3 ≤ m) : LocalC d m :=
  local_continuous hm

theorem target_r3_all_m :
    ∀ d m : ℕ, 3 ≤ m → LocalC d m ∧
      ∀ n : ℕ, 1 ≤ n → LocalBound d n m ∧ LocalE d n m ∧ LocalL d n m :=
  fun d m hm => ⟨localC_all_m d m hm, fun n hn =>
    ⟨localBound_all_m d n m hm hn, localE_all_m d n m hm hn, localL_all_m d n m hm hn⟩⟩

theorem strict_finite {d n m : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (A B : Mat d) (hA : A.PosDef) (hB : shape m B)
    (hw : window m ((n : ℝ) • CFC.log A)) (hne : ¬ Commute ((n : ℝ) • CFC.log A) B) :
    (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re < (RefinedBMV.wordAvg n m A B).re := by
  obtain ⟨K,c,r,hc⟩ := hw
  exact sub_pos.mp ((strict_centered hm hc hB.1 hne).trans_le
    (localBound_all_m d n m hm hn A B K c r hA hB hc))

theorem strict_continuum {d m : ℕ} (hm : 3 ≤ m)
    (H B : Mat d) (hH : H.IsHermitian) (hB : shape m B)
    (hw : window m H) (hne : ¬ Commute H B) : 0 < continuousDefect m H B := by
  obtain ⟨K,c,r,hc⟩ := hw
  exact (strict_centered hm hc hB.1 hne).trans_le (localC_all_m d m hm H B K c r hH hB hc)

theorem trace_derivative {d : ℕ} (m : ℕ) (H B : Mat d) :
    iteratedDeriv m (fun t : ℝ => (exp (H + (t : ℂ) • B)).trace.re) 0 =
      ∑' k, (RefinedBMV.wordAvg k m H B).re / k.factorial := by
  have hs (t : ℝ) : (t : ℂ) • B = t • B := algebraMap_smul ℂ t B
  simp_rw [hs]
  exact coeff_series m H B

theorem zero_radius {d n m : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) (c : ℝ) (B : Mat d) :
    defect n m (exp ((n : ℝ)⁻¹ • c • (1 : Mat d))) B = 0 ∧
      continuousDefect m (c • (1 : Mat d)) B = 0 :=
  ⟨scalar_defect B c (by omega) hn, scalar_continuum B c (by omega)⟩

end
end RefinedBMV.Phase5R3
