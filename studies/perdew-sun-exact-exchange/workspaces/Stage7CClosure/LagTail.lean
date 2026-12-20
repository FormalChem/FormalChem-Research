import Stage7CClosure.Decay
import Stage7CClosure.Floors
import Stage7CClosure.PanelChecks
import Stage7BridgeRepair.S7SmallScaleSplit

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

theorem monomial_le {j x : ℕ} (hj : j ≤ 12) {v : ℝ} (hx : (x : ℝ) ≤ v) :
    max (j : ℝ) v ^ j * Real.exp (-max (j : ℝ) v) ≤
      (monomial j x : ℝ) / 27^180 := by
  let r := min 180 (max j x)
  have hr : r ≤ 180 := min_le_left _ _
  have h1 : (j : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show j ≤ r by unfold r; omega)
  have h2 : (r : ℝ) ≤ max (j : ℝ) v := by
    have h := (Nat.cast_le (α := ℝ)).mpr (show r ≤ max j x from min_le_right _ _)
    rw [Nat.cast_max] at h
    exact h.trans (max_le_max le_rfl hx)
  refine (pow_mul_exp_antitoneOn j h1 (h1.trans h2) h2).trans ?_
  refine (mul_le_mul_of_nonneg_left (exp_cut (n := r) (x := r) le_rfl)
    (by positivity : (0 : ℝ) ≤ (r : ℝ)^j)).trans_eq ?_
  change _ = ((r^j * 10^r * 27^(180-r) : ℕ) : ℝ) / 27^180
  push_cast
  rw [show (27 : ℝ)^180 = 27^r * 27^(180-r) by
    rw [← pow_add, Nat.add_sub_of_le hr], div_pow]
  field_simp

theorem lagDen_pos : (0 : ℝ) < lagDen := by unfold lagDen; positivity

theorem tail_le {k : ℕ} (hk : k ≤ 12) {x : ℕ} {v : ℝ} (hx : (x : ℝ) ≤ v) :
    lagTail k v ≤ (lagN k x : ℝ) / lagDen := by
  rw [lagTail, lagN, total_fin, Finset.sum_range, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [lag_abs_coeff k hk]
  refine (mul_le_mul_of_nonneg_left (monomial_le (j := j.val) (by omega) hx)
    (by positivity : (0:ℝ) ≤ (coeffN k j.val : ℝ) / 4096)).trans_eq ?_
  rw [div_mul_div_comm, lagDen]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem arg_le (i : Fin 8) (lo : ℕ) :
    (arg i.val lo : ℝ) ≤ rateE i * (location lo)^2 := by
  have h := (Nat.cast_le (α := ℝ)).mpr
    (Nat.div_mul_le_self (pN i.val * lo^2) (2^35 * unitR^2))
  change (((arg i.val lo) * (2^35 * unitR^2) : ℕ) : ℝ) ≤ _ at h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  unfold rateE location
  rw [div_pow, div_mul_div_comm]
  exact (le_div_iff₀ (by have := unit_pos; positivity)).mpr h

def K (k : Fin 7) : ℝ := scaleK k.val / 100
def P (i : Fin 8) : ℝ := pref i.val / 10000

theorem pref_le (i : Fin 8) : s6Pi32 (rateE i) ≤ P i ∧ P i ≤ 5000 := by
  have hh := each_lt pref_limits i.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have h := (Nat.cast_le (α := ℝ)).mpr hh.1
  have hu := (Nat.cast_le (α := ℝ)).mpr hh.2
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h hu
  unfold P
  refine ⟨?_, (div_le_iff₀ (by norm_num)).mpr hu⟩
  have ha : 0 < rateE i := certificate.p_pos i
  have hb := div_le_div_of_nonneg_left ha.le (by norm_num : (0:ℝ) < 3) Real.pi_gt_three.le
  refine (Real.rpow_le_rpow (div_nonneg ha.le Real.pi_pos.le) hb
    (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ rateE i / 3),
    show (3/2:ℝ)*((2:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, rateE,
    div_div, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm (2^35 : ℝ)]
  exact h

theorem pair_limit (k l : Fin 7) : K k * K l * lagTail (k.val + l.val) 0 ≤ 2000000000 := by
  have ht := tail_le (k := k.val+l.val) (by omega) (x := 0) (v := 0) (by simp)
  have hc := each_lt (each_lt lag_pair_limit k.isLt) l.isLt
  rw [decide_eq_true_eq] at hc
  have hr := (Nat.cast_le (α := ℝ)).mpr hc
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
  unfold K
  refine (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ ((scaleK k.val : ℝ)/100) * (scaleK l.val / 100))).trans ?_
  rw [div_mul_div_comm, div_mul_div_comm, div_le_iff₀ (by have := lagDen_pos; positivity)]
  simpa only [sq, mul_assoc] using hr

theorem single_limit (l : Fin 7) : K l * lagTail l.val 0 ≤ 2000000000 := by
  have ht := tail_le (k := l.val) (by omega) (x := 0) (v := 0) (by simp)
  have hc := each_lt lag_single_limit l.isLt
  rw [decide_eq_true_eq] at hc
  have hr := (Nat.cast_le (α := ℝ)).mpr hc
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hr
  unfold K
  refine (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (scaleK l.val : ℝ)/100)).trans ?_
  rw [div_mul_div_comm, div_le_iff₀ (by have := lagDen_pos; positivity)]
  simpa only [mul_assoc] using hr

end Stage7C
