import Stage7CClosure.AdaptiveControl
import Stage7CClosure.AdaptiveSecant

noncomputable section
namespace Stage7C.Adaptive
open Signed Factored PerdewSunSchurPSD PerdewSunSchurPSD6 General
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def gap (a b : ℝ) := Real.exp (-min a b) * yukawaPhi (max a b-min a b)
def number (a : ℕ) : ℝ := a/2^180

theorem gap_anti {a b c d : ℝ} (h : a ≤ c) (g : b ≤ d) : gap c d ≤ gap a b := by
  have e (u v : ℝ) :
      gap u v = ∫ s in (0:ℝ)..1, Real.exp (-(min u v*(1-s)+max u v*s)) := by
    rw [gap,yukawaPhi,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e,e]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro s hs
  exact Real.exp_le_exp.mpr (neg_le_neg (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_min h g) (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_right (max_le_max h g) hs.1)))

theorem gap_eq (a b : ℝ) {u : ℝ} (hu : 0 < u) :
    gap (a*u) (b*u) = General.quotient a b u := by
  rw [gap,General.quotient]
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_right h hu.le),
      max_eq_right (mul_le_mul_of_nonneg_right h hu.le),abs_of_nonneg (sub_nonneg.mpr h),
      sub_mul,neg_mul]
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_right h hu.le),
      max_eq_left (mul_le_mul_of_nonneg_right h hu.le),abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub,sub_mul,neg_mul]

theorem exp_at (a : ℕ) : Has (atRate a) (Real.exp (-(number a))) := by
  have h := ((point_has a).down (by decide : 0 < 2^52)).decay (by unfold val; positivity)
  refine Eq.mp (congrArg (Has _) ?_) h
  norm_num [val,unit,number]
  ring_nf

theorem gap_has (x y : ℕ) : Has (quotientAt x y) (gap (number x) (number y)) := by
  have e : min (number x) (number y) = number (min x y) := by
    simp [number,min_div_div_right (by positivity : (0:ℝ) ≤ 2^180)]
  have e' : max (number x) (number y) = number (max x y) := by
    simp [number,max_div_div_right (by positivity : (0:ℝ) ≤ 2^180)]
  rw [gap,e,e',quotientAt]
  let a := min x y
  let b := max x y
  have hab : a ≤ b := (min_le_left x y).trans (le_max_left _ _)
  change Has (if a = b then atRate a else (((atRate a).sub (atRate b)).scale (2^180)).down (b-a))
    (Real.exp (-number a) * yukawaPhi (number b-number a))
  rcases hab.eq_or_lt with h|h
  · rw [h,ite_eq_left rfl,sub_self,yukawaPhi_zero,mul_one]; exact exp_at _
  rw [ite_eq_right h.ne]
  have hn : number a < number b := div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)
  rw [yukawaPhi_of_ne_zero (sub_pos.mpr hn).ne',← mul_div_assoc,mul_sub,mul_one,← Real.exp_add,
    show -number a + -(number b-number a) = -number b by ring]
  refine Eq.mp (congrArg (Has _) ?_) ((((exp_at a).sub (exp_at b)).scale (2^180)).down
    (Nat.sub_pos_of_lt h))
  rw [show number b - number a = ((↑(b-a:ℕ):ℝ)/2^180) by rw [Nat.cast_sub h.le]; unfold number; ring]
  push_cast
  ring

theorem fraction (i j : Full.YI) (b : ℕ) :
    Has (fracAt b i.val j.val) (rateY j*val b/(rateY i+rateY j*val b)) := by
  have hi : 0 < (yN i.val:ℝ) := (div_pos_iff_of_pos_right (by positivity)).mp
    (show 0 < rateY i from certificate.y_pos i)
  have h0 := Nat.cast_pos.mp hi
  have hd : 0 < yN i.val*unit+yN j.val*b := by unfold unit; positivity
  refine Eq.mp (congrArg (Has _) ?_) ((point_has (↑(yN j.val*b*unit:ℕ):ℤ)).down hd)
  norm_num [val,unit,rateY]
  field_simp

end Stage7C.Adaptive
