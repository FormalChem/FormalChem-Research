import Stage7CClosure.FullYukawa

noncomputable section
namespace Stage7C.General
open PerdewSunSchurPSD PerdewSunSchurPSD6 Full Dyad
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/-- The divided difference remains bounded for coincident screening rates. -/
def quotient (a b u : ℝ) := Real.exp (-min a b * u) * yukawaPhi (|b-a| * u)

theorem divided (a b : ℝ) {u : ℝ} (hu : 0 < u) :
    (a-b)*u*quotient a b u = Real.exp (-(b*u)) - Real.exp (-(a*u)) := by
  unfold quotient
  rcases lt_trichotomy a b with h|rfl|h
  · rw [min_eq_left h.le,abs_of_pos (sub_pos.mpr h),
      yukawaPhi_of_ne_zero (mul_pos (sub_pos.mpr h) hu).ne',neg_mul]
    have e : Real.exp (-(b*u)) = Real.exp (-(a*u))*Real.exp (-((b-a)*u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have := sub_pos.mpr h
    field_simp
    ring
  · simp
  · rw [min_eq_right h.le,abs_of_neg (sub_neg.mpr h),neg_sub,
      yukawaPhi_of_ne_zero (mul_pos (sub_pos.mpr h) hu).ne',neg_mul]
    have e : Real.exp (-(a*u)) = Real.exp (-(b*u))*Real.exp (-((a-b)*u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have := sub_pos.mpr h
    field_simp

def correction (t u : ℝ) (j : YI) :=
  (Real.exp (-(rateY j*t*u)) - 1) * ((rateY j*t)^2/(4*Real.pi))

theorem correction_le {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (j : YI) :
    |correction t u j| ≤ rateY j^3 * (u*t^3/(4*Real.pi)) := by
  have hy : 0 < rateY j := certificate.y_pos j
  have he : Real.exp (-(rateY j*t*u)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [correction,abs_mul,abs_of_nonpos (sub_nonpos.mpr he),neg_sub,
    abs_of_nonneg (by positivity : 0 ≤ (rateY j*t)^2/(4*Real.pi))]
  have h : 1 - Real.exp (-(rateY j*t*u)) ≤ rateY j*t*u := by
    linarith only [Real.add_one_le_exp (-(rateY j*t*u))]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (rateY j*t)^2/(4*Real.pi))).trans_eq (by ring)

def extra (t u : ℝ) (i j : YI) :=
  (rateY j*t)^4/(4*Real.pi*(rateY i+rateY j*t))*u*quotient (rateY i) (rateY j*t) u

theorem extra_le {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (i j : YI) :
    |extra t u i j| ≤ (rateY j^4 / rateY i) * (u*t^4/(4*Real.pi)) := by
  have ha : 0 < rateY i := certificate.y_pos i
  have hb : 0 < rateY j := certificate.y_pos j
  have hs : 0 < min (rateY i) (rateY j*t) := lt_min ha (by positivity)
  have hφ : 0 ≤ quotient (rateY i) (rateY j*t) u :=
    mul_nonneg (Real.exp_pos _).le (yukawaPhi_pos _).le
  have hφ' : quotient (rateY i) (rateY j*t) u ≤ 1 := by
    exact (mul_le_of_le_one_left (yukawaPhi_pos _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hu.le))).trans
      (yukawaPhi_le_one (by positivity))
  unfold extra
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) hφ').trans ?_
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < 4*Real.pi*rateY i) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : 0 ≤ rateY j*t)) (by positivity))) hu.le).trans_eq ?_
  ring

def yModel (t u : ℝ) (i : Option YI) (j : YI) :=
  shape u i * (rateY j^2*(t^2/(4*Real.pi))) + correction t u j

theorem expand_y {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (i : Option YI) (j : YI) :
    u * yukawaEntry6 rateY 1 t u i (some j) =
      yModel t u i j + i.elim 0 (fun k => extra t u k j) := by
  cases i with
  | none =>
    simp only [yukawaEntry6,yukawaSingle,yModel,shape,correction,Option.elim,neg_mul]
    field_simp
    ring
  | some i =>
    have ha : 0 < rateY i := certificate.y_pos i
    have hb : 0 < rateY j := certificate.y_pos j
    have h := divided (rateY i) (rateY j*t) hu
    simp only [yukawaEntry6,mul_one,yukawaPair,yModel,shape,correction,Option.elim,extra]
    rw [mul_assoc _ (Real.exp _) (yukawaPhi _)]
    unfold quotient at h
    rw [show Real.exp (-(rateY i*u)) = Real.exp (-(rateY j*t*u)) -
      (rateY i-rateY j*t)*u*quotient (rateY i) (rateY j*t) u by unfold quotient; linarith only [h]]
    unfold quotient
    field_simp
    ring

end Stage7C.General
