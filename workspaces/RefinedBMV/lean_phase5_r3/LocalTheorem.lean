import ContinuumLimit
import WordBound
import TailBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


def exponentialGap (n m : ℕ) (H B : Mat d) :=
  (wordAvg n m (exp ((n : ℝ)⁻¹ • H)) B).re -
    (((exp ((m : ℝ)⁻¹ • H) * B)^m).trace).re

theorem exp_gap_eq_defect (hn : 1 ≤ n) (m : ℕ) (H B : Mat d) (hH : H.IsHermitian) :
    exponentialGap n m H B = defect n m (exp ((n : ℝ)⁻¹ • H)) B := by
  rw [exponentialGap, defect, scaled_exp_rpow H hH hn m]

private theorem trace_cyclic_pow (A B : Mat d) (r : ℕ) (hr : 1 ≤ r) :
    ((A * B) ^ r).trace = ((B * A) ^ r).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [pow_succ, ← mul_assoc, mul_pow_mul, Matrix.trace_mul_comm, ← mul_assoc, ← pow_succ']

theorem grid_trace (K B : Mat d) (n : ℕ) (a : Fin m → ℕ) (r : ℝ) :
    blockTrace (exp ((n : ℝ)⁻¹ • r • K)) B a = gapTrace K B r (grid n a) := by
  have he (i : Fin m) : exp ((n : ℝ)⁻¹ • r • K) ^ a i = exp ((r * grid n a i) • K) := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, grid]
    congr 2
    ring
  simp only [blockTrace, gapTrace, he]

theorem balanced_trace (K B : Mat d) (hm : 1 ≤ m) (r : ℝ) :
    (((exp ((m : ℝ)⁻¹ • r • K) * B) ^ m).trace).re =
      gapTrace K B r (fun _ : Fin m => (m : ℝ)⁻¹) := by
  rw [trace_cyclic_pow _ _ _ hm, gapTrace, List.ofFn_const, List.prod_replicate,
    smul_smul, mul_comm (m : ℝ)⁻¹]

theorem exponentialGap_series {K : Mat d} (hK : K.IsHermitian) (B : Mat d)
    (n : ℕ) (hm : 1 ≤ m) (r : ℝ) :
    HasSum (fun k => r^k / k.factorial * momentDelta n m hK B k)
      (exponentialGap n m (r • K) B) := by
  rw [exponentialGap, block_average hm, balanced_trace K B hm]
  simp_rw [grid_trace]
  have ha := hasSum_sum (s := compositions n m) (fun a _ => gapTrace_series hK B hm r (grid n a))
  have hb := gapTrace_series hK B hm r (fun _ => (m : ℝ)⁻¹)
  refine ((ha.mul_left ((compositions n m).card : ℝ)⁻¹).sub hb).congr_fun fun k => ?_
  rw [momentDelta, mul_sub, mul_left_comm, mul_sum]

theorem exponentialGap_zero (K B : Mat d) (n : ℕ) (hm : 1 ≤ m) :
    exponentialGap n m ((0 : ℝ) • K) B = 0 := by
  rw [exponentialGap, block_average hm, balanced_trace K B hm]
  simp_rw [grid_trace]
  simp only [gapTrace, zero_mul, zero_smul, NormedSpace.exp_zero, mul_one,
    List.ofFn_const, List.prod_replicate, sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (compositions_card_ne_zero n m hm), one_mul, sub_self]

theorem exponentialGap_lower {K B : Mat d} (hK : K.IsHermitian) (hx : ‖K‖ ≤ 1)
    (hn : 1 ≤ n) (hm : 3 ≤ m) (hB : shape m B) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ radius m) :
    r^2 * energy m K B hB.1 / (8 * m * ((m : ℝ)+1)) ≤ exponentialGap n m (r • K) B := by
  have hm' : 1 ≤ m := by omega
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  let E := energy m K B hB.1
  have he := energy_nonneg m K B hB.1
  have hp : 0 ≤ tailPrice m := by
    have h : 0 ≤ (m : ℝ)-1 := by linarith
    unfold tailPrice
    positivity
  have hb := all_moments_bound hK hx hB.1 hm' hn
  have ht := series_tail_lower (momentDelta n m hK B) hr (hr'.trans (radius_bound hm))
    (mul_nonneg hp he) (exponentialGap_series hK B n hm' r)
    (by simpa [swapPrice] using hb 0) (by simpa [swapPrice] using hb 1)
    (fun k hk => by
      rw [mul_right_comm]
      exact (neg_le_neg (swapPrice_le he hm hk)).trans (hb k))
  have hq := momentDelta_lower hK hn hm hB
  have hu : 729*r*tailPrice m ≤ 1 / (8 * m * ((m : ℝ)+1)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num : (0 : ℝ) ≤ 729))
      hp).trans_eq (radius_exact hm)
  have hv := mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg r) he)
  have hw := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ r^2/2)
  have eq : r^2 / 2 * (E / (2 * m * ((m : ℝ)+1))) =
      2 * (r^2 * E / (8 * m * ((m : ℝ)+1))) := by field_simp; ring
  change r^2 / 2 * (E / (2 * m * ((m : ℝ)+1))) ≤ _ at hw
  rw [eq] at hw
  unfold E at hw
  rw [one_div, ← div_eq_inv_mul] at hv
  have hrest : 729*r^3*(tailPrice m * energy m K B hB.1) ≤
      r^2 * energy m K B hB.1 / (8 * m * ((m : ℝ)+1)) :=
    (le_of_eq (by ring : 729*r^3*(tailPrice m * energy m K B hB.1) =
      729*r*tailPrice m * (r^2 * energy m K B hB.1))).trans hv
  linarith only [ht, hrest, hw]

theorem exponentialGap_scalar_add (hn : 1 ≤ n) (hm : 1 ≤ m) (c : ℝ) (H B : Mat d) :
    exponentialGap n m (c • (1 : Mat d) + H) B = Real.exp c * exponentialGap n m H B := by
  have ex (l : ℕ) : exp ((l : ℝ)⁻¹ • (c • (1 : Mat d) + H)) =
      Real.exp ((l : ℝ)⁻¹ * c) • exp ((l : ℝ)⁻¹ • H) := by
    rw [smul_add, smul_smul, exp_scalar_add]
  have hp (l : ℕ) (hl : 1 ≤ l) : Real.exp ((l : ℝ)⁻¹ * c) ^ l = Real.exp c := by
    rw [← Real.exp_nat_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hw := wordAvg_scale n m (exp ((n : ℝ)⁻¹ • H)) B (Real.exp ((n : ℝ)⁻¹ * c)) 1
  rw [one_smul, one_pow, one_mul, hp n hn] at hw
  rw [exponentialGap, ex n, ex m, hw, smul_mul_assoc, smul_pow, hp m hm,
    Matrix.trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
    exponentialGap, mul_sub]

theorem local_bound (hn : 1 ≤ n) (hm : 3 ≤ m) : LocalBound d n m := by
  rintro A B K c r hA hB ⟨hK,hx,hr,hr',he⟩
  have hH : (c • (1 : Mat d) + r • K).IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all c)).add (hK.smul (IsSelfAdjoint.all r))
  have hA' : exp ((n : ℝ)⁻¹ • (c • (1 : Mat d) + r • K)) = A := by
    rw [← he, inv_smul_smul₀ (by positivity), CFC.exp_log A hA.isStrictlyPositive]
  have hg := exp_gap_eq_defect hn m _ B hH
  rw [hA', exponentialGap_scalar_add hn (by omega)] at hg
  rw [← hg, mul_assoc (Real.exp c), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exponentialGap_lower hK hx hn hm hB hr hr')
    (Real.exp_pos c).le

theorem local_continuous (hm : 3 ≤ m) : LocalC d m :=
  localC_of_bounds (fun _ hn => local_bound hn hm)

theorem scalar_defect (B : Mat d) (c : ℝ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    defect n m (exp ((n : ℝ)⁻¹ • c • (1 : Mat d))) B = 0 := by
  have hh : (c • (1 : Mat d)).IsHermitian := isHermitian_one.smul (IsSelfAdjoint.all c)
  rw [← exp_gap_eq_defect hn m _ B hh]
  have e := exponentialGap_scalar_add hn hm c ((0 : ℝ) • B) B
  rw [exponentialGap_zero _ _ _ hm, zero_smul, add_zero, mul_zero] at e
  exact e

theorem scalar_continuum (B : Mat d) (c : ℝ) (hm : 1 ≤ m) :
    continuousDefect m (c • (1 : Mat d)) B = 0 := by
  have h := defect_limit m (c • (1 : Mat d)) B (isHermitian_one.smul (IsSelfAdjoint.all c))
  refine tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact scalar_defect B c hm hn

end
end RefinedBMV.Phase5R3
