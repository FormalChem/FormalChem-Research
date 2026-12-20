import Stage7CClosure.PanelEval

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6 PerdewSunSchurPSD.MellinInterval
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- Round only the analytic envelope. Raising a rounded width ratio to
power 17 before multiplying by M can spend an entire nodal error allowance. -/
def majorant (z : S6Box) : ℚ := (Reflect.panelM z).box.p.hi / (2:ℚ)^160

def costUpper (z : S6Box) : ℚ :=
  let ru := max (7/4000:ℚ) (z.uc/2)
  4 * majorant z * ((z.tb-z.ta)/(4*(z.ta/2)))^17 +
    24 * majorant z * ((z.ud-z.uc)/(4*ru))^17 + 34 * (1/2^96)

def remainderCheck (z : S6Box) := (Reflect.panelM z).ok && decide (costUpper z ≤ z.rem)

theorem bound {z : S6Box} (h : (Reflect.panelM z).ok = true) :
    s6PanelM certificate spec.alpha z.tb z.ud z.uc rMin false ≤ (majorant z:ℝ) := by
  have hm := ((Reflect.panelM z).sound h).2
  refine (hm.trans (sub_le_self _ (R_nonneg _))).trans_eq ?_
  simp only [majorant,R,Q,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
    Nat.cast_pow,Nat.cast_ofNat]

theorem remainder_le {z : S6Box} (h : remainderCheck z = true)
    (ha : 0 < (z.ta:ℝ)) (ht : (z.ta:ℝ) < z.tb) (hu : (z.uc:ℝ) < z.ud) :
    remainder z ≤ z.rem := by
  obtain ⟨hm,he⟩ := Bool.and_eq_true_iff.mp h
  have hM := bound hm
  refine le_trans ?_ (Rat.cast_le.mpr (of_decide_eq_true he))
  simp only [remainder,costUpper,s6DctRt,s6DctRu,Bool.false_eq_true,ite_false,
    rMin,eps,Rat.cast_add,Rat.cast_sub,Rat.cast_max,Rat.cast_mul,Rat.cast_div,
    Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one]
  have hr : 0 < max (7/4000:ℝ) ((z.uc:ℝ)/2) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine add_le_add ?_ le_rfl
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num))
      (pow_nonneg (div_nonneg (sub_nonneg.mpr ht.le) (by positivity)) _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num))
      (pow_nonneg (div_nonneg (sub_nonneg.mpr hu.le) (by positivity)) _))

end Stage7C.Phase
