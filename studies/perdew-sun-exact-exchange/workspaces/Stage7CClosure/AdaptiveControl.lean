import Stage7CClosure.AdaptivePhase

noncomputable section
namespace Stage7C.Adaptive
open Signed Factored Full PerdewSunSchurPSD PerdewSunSchurPSD6 General
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {a b x k : ℕ} {t u : ℝ}

theorem phi_lower {z : ℝ} (hz : 0 < z) : 1-z ≤ yukawaPhi z := by
  rw [yukawaPhi_of_ne_zero hz.ne',le_div_iff₀ hz,Real.exp_neg]
  have he := inv_anti₀ (by positivity : 0 < z+1) (Real.add_one_le_exp z)
  have hh : (z+1)⁻¹ ≤ 1-(1-z)*z := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [pow_pos hz 3]
  linarith only [he,hh]

theorem phi_has (j : YI) (ht : 0 < t) (hu : 0 < u) (hx : t*u ≤ val x) :
    Has ⟨max 0 ((unit:ℤ)-((yVal j.val).mul (point x)).hi),unit⟩
      (yukawaPhi (rateY j*t*u)) := by
  have hr : 0 < rateY j := certificate.y_pos j
  have hy : Has (yVal j.val) (rateY j) := by
    unfold yVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [rateY,val,unit]; ring
  have he := (unit_has.sub (hy.mul (point_has x))).1
  have h : 1-rateY j * val x ≤ yukawaPhi (rateY j*t*u) := by
    rw [mul_assoc]
    exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hx hr.le)).trans (phi_lower (by positivity))
  constructor
  · rcases le_total 0 ((unit:ℤ)-((yVal j.val).mul (point x)).hi) with hh|hh
    · rw [max_eq_right hh,sub_eq_add_neg]
      exact he.trans h
    · rw [max_eq_left hh]
      simpa only [val,Int.cast_zero,zero_div] using (yukawaPhi_pos (rateY j*t*u)).le
  · exact (yukawaPhi_le_one (by positivity)).trans unit_has.2

def mixing (t u : ℝ) (i j : YI) :=
  rateY j*t/(rateY i+rateY j*t) * General.quotient (rateY i) (rateY j*t) u

def priceY (t u : ℝ) (j : YI) :=
  (-(∑ i : Option YI, yf t i j) * yukawaPhi (rateY j*t*u) +
    ∑ i : YI, yf t (some i) j * mixing t u i j) * (rateY j*(rateY j^2/(4*Real.pi)))

theorem model_has (h : phaseOK (center a b) a b = true)
    (ht : val a < t) (ht' : t ≤ val b) (hu : 0 < u) (hx : t*u ≤ val x) (j : YI) :
    Has (modelY screening a b x j.val) (priceY t u j) := by
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  have hy : Has (yVal j.val) (rateY j) := by
    unfold yVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [rateY,val,unit]; ring
  have hc := entryY_has h ht ht' 0 j.val (by decide) j.isLt
  rw [proj_zero] at hc
  refine (((hc.neg.mul (phi_has j ht0 hu hx)).add ?_).mul (hy.mul (yuk_pref_has j)))
  refine has_sum (F := fun i => (entryY screening a b (i+1) j.val).mul (ratio b i j.val))
    (fun i : YI => ?_)
  have he := entryY_has h ht ht' (i.val+1) j.val (by omega) j.isLt
  rw [proj_succ] at he
  exact he.mul (ri_upper i j hu ht0 ht')

theorem control_le (h : controlY screening a b x k = true)
    (ht : val a < t) (ht' : t ≤ val b) (hu : 0 < u) (hx : t*u ≤ val x) : Ybound t u k := by
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  rw [controlY,Bool.and_eq_true,decide_eq_true_eq] at h
  have hm := (has_sum (F := modelY screening a b x) (model_has h.1 ht ht' hu hx)).2
  have hk : (∑ j, priceY t u j) ≤ k := by
    refine hm.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr h.2) upos.le).trans_eq ?_)
    rw [Int.cast_natCast,Nat.cast_mul,mul_div_cancel_right₀ _ upos.ne']
  refine combineY ht0 hu (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (by positivity)))
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j : YI => yf t (some i) j * extra t u i j),
    ← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr : 0 < rateY j := certificate.y_pos j
  rw [priceY,add_mul,add_mul]
  congr 1
  · rw [← Finset.sum_mul,correction,yukawaPhi_of_ne_zero (by positivity)]
    field_simp
    ring
  · rw [Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mixing,extra]
    have hi : 0 < rateY i := certificate.y_pos i
    field_simp

end Stage7C.Adaptive
