import Stage7CClosure.TailBounds
import Stage7CClosure.Interior

noncomputable section
namespace Stage7C.Phase.Envelope
open PerdewSunSchurPSD6 Dyad
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem exp_six : Real.exp 6 ≤ 405 := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 6
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  exact h.trans (by norm_num)

theorem exp_five : Real.exp (5 + 173/1000) ≤ 181 := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  have hh : Real.exp (173/1000) ≤ 1000/827 := by
    rw [← neg_neg (173/1000:ℝ),Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (-(173/1000))]
  rw [Real.exp_add]
  exact (mul_le_mul h hh (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem inflateE (b : Fin certificate.nBE) :
    s6ModeInflation (certificate.E b).mode ≤ 181 := by
  have h : each (fun i => decide ((block blocksE i).freq ≤ 79)) blocksE.length = true := by
    decide +kernel
  have hw : ((block blocksE b.val).freq : ℝ) ≤ 79 := by
    exact_mod_cast of_decide_eq_true (each_lt h b.isLt)
  change Real.exp (|((block blocksE b.val).freq : ℝ) / 8| * (Real.pi/6)) ≤ _
  rw [abs_of_nonneg (by positivity)]
  apply le_trans _ exp_five
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul (div_le_div_of_nonneg_right hw (by norm_num))
    (div_le_div_of_nonneg_right Real.pi_lt_d4.le (by norm_num))
    (by positivity) (by norm_num)).trans (by norm_num)

theorem inflateY (b : Fin certificate.nBY) :
    s6ModeInflation (certificate.Y b).mode ≤ 405 := by
  have h : each (fun i => decide ((block blocksY i).freq ≤ 89)) blocksY.length = true := by
    decide +kernel
  have hw : ((block blocksY b.val).freq : ℝ) ≤ 89 := by
    exact_mod_cast of_decide_eq_true (each_lt h b.isLt)
  change Real.exp (|((block blocksY b.val).freq : ℝ) / 8| * (Real.pi/6)) ≤ _
  rw [abs_of_nonneg (by positivity)]
  apply le_trans _ exp_six
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul (div_le_div_of_nonneg_right hw (by norm_num))
    (div_le_div_of_nonneg_right Real.pi_lt_d4.le (by norm_num))
    (by positivity) (by norm_num)).trans (by norm_num)

theorem weightE (i j : Option EI) :
    ∑ b, cBlockEnvWeight (certificate.E b) i j ≤ 181 * E i j := by
  rw [E,Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (inflateE b) (cBlockAbsWeight_nonneg _ _ _)

theorem weightY (i j : Option (Fin 14)) :
    ∑ b, cBlockEnvWeight (certificate.Y b) i j ≤ 405 := by
  have h : each (fun a => each (fun b => decide (gy a b ≤ D)) 15) 15 = true := by
    decide +kernel
  have he := of_decide_eq_true (each_lt (each_lt h (y_slot i)) (y_slot j))
  have hy : Y i j ≤ 1 := by
    simpa only [val,div_self dpos.ne'] using ((y_weight_up i j).weaken he).2
  refine le_trans (b := 405 * Y i j) ?_ (by linarith only [hy])
  rw [Y,Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (inflateY b) (cBlockAbsWeight_nonneg _ _ _)

theorem hermite_contact {u : ℝ} (hu : 0 ≤ u) (hh : 3/2*u ≤ 114/100) :
    s6EnvHermiteContact certificate u ≤ 100000000 := by
  have hc : ∑ i, colW i * s6Pi32 (rateE i) ≤ 200000 := by
    have h : Up (∑ i, colW i * s6Pi32 (rateE i))
        (total (fun i => Dyad.mul (ec i) (prefactor i)) 8) :=
      Up.sum fun i => (col_up i).mul (pref_up i)
    have e := h.weaken (b := 200000 * D) (by decide +kernel)
    simpa only [nat_val,Nat.cast_ofNat] using e.2
  have h3 := pow_le_pow_left₀ (show 0 ≤ 3/2*u by positivity) hh 3
  refine le_trans (b := 181*(∑ i, colW i * s6Pi32 (rateE i))*(1+(3/2*u)^3)) ?_ ?_
  · rw [s6EnvHermiteContact,Finset.sum_comm,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    unfold colW
    simp only [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul]
    have hp := s6Pi32_nonneg (certificate.p_pos i).le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (weightE (some (i,k)) none) hp)
      (by positivity : 0 ≤ 1+(3/2*u)^3)) (s6PolyBound_nonneg _)).trans_eq ?_
    change _ * s6Pi32 (rateE i) * _ * _ = _
    ring
  · have he := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 181)
    exact (mul_le_mul he (add_le_add (le_refl 1) h3) (by positivity) (by norm_num)).trans
      (by norm_num)

theorem hermite_linear {u : ℝ} {b : ℕ} (hb : 0 < Dyad.val b) (heq : 3/2*u = Dyad.val b)
    (hcheck : total (fun i => total (fun j =>
      Dyad.mul (ep i j) (min (prefactor i) (Dyad.mul (prefactor j) (cube b)))) 8) 8 ≤
        3760000000000 * D) :
    s6EnvHermiteLinear certificate u ≤ 681000000000000 := by
  let P := fun (i j : Fin 8) => s6Pi32 (min (rateE i) (rateE j * Dyad.val b ^ 2))
  have h : Up (∑ i, ∑ j, matW i j * P i j) (total (fun i => total (fun j =>
      Dyad.mul (ep i j) (min (prefactor i) (Dyad.mul (prefactor j) (cube b)))) 8) 8) :=
    Up.sum fun i => Up.sum fun j => (mat_up i j).mul (min_pref i j hb)
  have hl := (h.weaken hcheck).2
  rw [nat_val,Nat.cast_ofNat] at hl
  refine le_trans (b := 181 * ∑ i, ∑ j, matW i j * P i j) ?_ (by linarith only [hl])
  rw [s6EnvHermiteLinear,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm]
  unfold matW
  simp only [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,heq]
  have hp := (min_pref i j hb).1
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (weightE (some (i,k)) (some (j,l))) hp) (s6PolyBound_nonneg _)).trans_eq ?_
  change _ * P i j * _ = _
  ring

end Stage7C.Phase.Envelope
