import Stage7CClosure.Dyadic
import Stage7CClosure.Laguerre
import Stage7CClosure.Weights

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6

set_option exponentiation.threshold 1024

theorem cos_le (i : ℕ) (hi : i ≤ 80) : Real.sqrtTwoAddSeries 0 i ≤ val (cosine i) := by
  induction i with
  | zero => simpa only [Real.sqrtTwoAddSeries] using nn (cosine 0)
  | succ i ih =>
    have h := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true (each_lt cosine_ok hi))
    push_cast at h
    rw [Real.sqrtTwoAddSeries, Real.sqrt_le_left (nn _)]
    refine (add_le_add le_rfl (ih (by omega))).trans ?_
    have hd := dpos
    unfold val
    field_simp
    linarith only [h]

theorem pi_pos : 0 < val piLo := div_pos (by exact_mod_cast (by decide +kernel : 0 < piLo)) dpos

set_option maxRecDepth 8192 in
theorem pi_le : Lo Real.pi piLo := by
  unfold Lo
  apply le_trans _ (le_of_lt (Real.pi_gt_sqrtTwoAddSeries 80))
  rw [mul_comm, ← div_le_iff₀ (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [le_sub_comm]
  refine (cos_le 80 le_rfl).trans ?_
  have h := (Nat.cast_le (α := ℝ)).mpr (show
      cosine 80 * D * (2^81)^2 + piLo^2 ≤ 2 * D^2 * (2^81)^2 by decide +kernel)
  push_cast at h
  have hd := dpos
  unfold val
  field_simp
  norm_num at h ⊢
  linarith only [h]

theorem p_eq (i : Fin 8) : val (p i.val) = rateE i := by
  norm_num [val, p, scale35, D, rateE]
  ring

theorem y_eq (i : Fin 14) : val (y i.val) = rateY i := by
  norm_num [val, y, scale35, D, rateY]
  ring

theorem p_up (i : Fin 8) : Up (rateE i) (p i.val) := by rw [← p_eq]; exact exact_up _
theorem p_lo (i : Fin 8) : Lo (rateE i) (p i.val) := (p_eq i).le
theorem y_up (i : Fin 14) : Up (rateY i) (y i.val) := by rw [← y_eq]; exact exact_up _
theorem y_lo (i : Fin 14) : Lo (rateY i) (y i.val) := (y_eq i).le

theorem pref_up (i : Fin 8) : Up (s6Pi32 (rateE i)) (prefactor i.val) := by
  have hi : 0 < rateE i := certificate.p_pos i
  refine ⟨s6Pi32_nonneg hi.le, ?_⟩
  have h := (Nat.cast_le (α := ℝ)).mpr (of_decide_eq_true (each_lt prefactor_ok i.isLt))
  push_cast at h
  refine (Real.rpow_le_rpow (div_nonneg hi.le Real.pi_pos.le)
    (div_le_div_of_nonneg_left hi.le pi_pos pi_le) (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
  have hv := pi_pos
  apply (sq_le_sq₀ (by positivity) (nn _)).mp
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ rateE i / val piLo),
    show (3/2:ℝ)*((2:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← p_eq,
    val, val, div_div_div_cancel_right₀ dpos.ne', val, div_pow, div_pow,
    div_le_div_iff₀ (pow_pos ((div_pos_iff_of_pos_right dpos).mp pi_pos) 3) (pow_pos dpos 2)]
  exact h

theorem poly_up {k : ℕ} (hk : k ≤ 12) : Up (s6PolyBound k) (poly k) := by
  rw [s6PolyBound, Finset.sum_range]
  unfold poly
  apply Up.sum
  intro j
  rw [lag_abs_coeff k hk]
  have he : Lo (j.val : ℝ) (j.val*D) := (nat_val _).le
  refine Up.mul ?_ he.exp
  refine ⟨by positivity, le_of_eq ?_⟩
  norm_num [val, D]
  ring

end Stage7C.Dyad
