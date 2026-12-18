import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace W4Ionization.Unconditional.Screening.Refined
open Real Filter
noncomputable section
set_option maxHeartbeats 900000

-- Z = x^42, target excess x^36 and field energy 8 x^77.
def reach (x : ℝ) := 2 / x^5
def budget (x : ℝ) := 2 * x^31
def width (x a : ℝ) := a / (12 * x^6)

variable {x a r : ℝ}

theorem reach_pos (hx : 0 < x) : 0 < reach x := by unfold reach; positivity

theorem scale_min (hx : 0 < x) (hl : 50 ≤ x^3) : 7/2 ≤ x := by
  by_contra! h
  linarith only [pow_le_pow_left₀ hx.le h.le 3,hl]

theorem width_small (hx : 0 < x) (hl : 50 ≤ x^3) (ha : 0 < a) :
    width x a ≤ a/2 := by
  have hu : 1 ≤ x := by linarith only [scale_min hx hl]
  unfold width
  field_simp
  linarith only [one_le_pow₀ (n := 6) hu]

theorem reach_min (hx : 0 < x) (hl : 50 ≤ x^3) :
    1 ≤ 4 * x^14 * reach x := by
  have hu : 1 ≤ x := by linarith only [scale_min hx hl]
  unfold reach
  field_simp
  linarith only [one_le_pow₀ (n := 9) hu]

theorem far_cost (hx : 0 < x) (hl : 50 ≤ x^3) (hr : 0 < r) (hu : r ≤ reach x)
    {d : ℝ} (hd : 0 ≤ d) :
    (2 * (8*x^77 + (25000*x^42 + 154*x^28*d)/r^2) + d^2/(6*r))*r^3 ≤
      82 * budget x ^ 2 + 13/60 * (d*r)^2 := by
  have hb : 0 < budget x := by unfold budget; positivity
  have h₁ : 16*x^77*r^3 ≤ 32*budget x^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hu 3)
      (by positivity : 0 ≤ 16*x^77)).trans_eq ?_
    unfold reach budget
    field_simp
    ring
  have h₂ : 50000*x^42*r ≤ budget x^2 := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 50000*x^42)).trans ?_
    unfold reach budget
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/2) (scale_min hx hl) 25]
  have h₃ : 308*x^28 ≤ 31/10 * budget x := by
    unfold budget
    linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg hx.le 28),pow_nonneg hx.le 28]
  rw [show (2 * (8*x^77 + (25000*x^42 + 154*x^28*d)/r^2) + d^2/(6*r))*r^3 =
    16*x^77*r^3 + 50000*x^42*r + 308*x^28*(d*r) + (d*r)^2/6 by field_simp; ring]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (mul_nonneg hd hr.le),
    sq_nonneg (d*r - 31*budget x),sq_nonneg (budget x)]

-- A trial bound on every layer test propagates inward by adding one annulus.
theorem inward {x z R : ℝ} (hx : 0 < x) (_hz : 0 ≤ z)
    {P : ℝ → ℝ → Prop} {D : ℝ → ℝ}
    (cap : ∀ u, 0 < u → u ≤ R → D u ≤ z)
    (cost : ∀ u w, 0 < u → u ≤ R → P u w →
      w*u^3 ≤ 82 * budget x ^ 2 + 13/60 * (D u*u)^2)
    (step : ∀ u w, 0 < u → u ≤ R → P u w →
      P (19*u/20) (w + D u^2 * (1/(19*u/20) - 1/u)))
    (pos : ∀ u, 0 < u → u ≤ R → 0 ≤ D u)
    {w : ℝ} (hr : 0 < r) (hu : r ≤ R) (hp : P r w) :
    w*r^3 ≤ 360 * budget x^2 := by
  by_contra! h
  have aux (j : ℕ) (v s : ℝ) (hv : 0 < v) (hle : v ≤ R) (hP : P v s)
      (hbig : 360 * budget x^2 < s*v^3) :
      360 * budget x^2 ≤ ((19/20:ℝ)^j * v*z)^2 := by
    induction j generalizing v s
    all_goals
      have hcost := cost v s hv hle hP
      have hd : 7/2 * (s*v^3) < (D v*v)^2 := by linarith only [hcost,hbig,sq_nonneg (budget x)]
    case zero =>
      rw [pow_zero,one_mul,mul_comm v z]
      have hh := pow_le_pow_left₀ (mul_nonneg (pos v hv hle) hv.le)
        (mul_le_mul_of_nonneg_right (cap v hv hle) hv.le) 2
      linarith only [hh,hd,hbig,sq_nonneg (budget x)]
    case succ j ih =>
      have hnext : 360*budget x^2 <
          (s + D v^2 * (1/(19*v/20) - 1/v))*(19*v/20)^3 := by
        rw [show (s + D v^2 * (1/(19*v/20) - 1/v))*(19*v/20)^3 =
          (19/20)^3 * (s*v^3 + (D v*v)^2/19) by field_simp; ring]
        linarith only [hbig,hd,sq_nonneg (budget x)]
      rw [pow_succ (19/20:ℝ) j,show (19/20:ℝ)^j*(19/20)*v = (19/20:ℝ)^j*(19*v/20) by ring]
      exact ih _ _ (by positivity) (by linarith) (step v s hv hle hP) hnext
  have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 19/20) (by norm_num : (19:ℝ)/20 < 1)).mul_const r).mul_const z).pow 2
  have bad := ge_of_tendsto' hlim (fun j => aux j r w hr hu hp h)
  have hb : 0 < budget x := by unfold budget; positivity
  norm_num at bad
  nlinarith

theorem far_tail (hx : 0 < x) {D : ℝ} (hd : D^2 * (1/(2*reach x/3) - 1/reach x) *
    (2*reach x/3)^3 ≤ 360 * budget x^2) : D ≤ 50*x^36 := by
  have hr := reach_pos hx
  have he : budget x = reach x * x^36 := by unfold reach budget; field_simp
  rw [he,show D^2 * (1/(2*reach x/3) - 1/reach x) * (2*reach x/3)^3 =
    4/27 * D^2 * reach x^2 by field_simp; ring] at hd
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  linarith only [hd,sq_nonneg (reach x * x^36)]

theorem exterior_errors (hx : 0 < x) (hl : 50 ≤ x^3)
    {n : ℝ} (_hn : 0 ≤ n) (hn' : n ≤ 2*x^42) (ha : 0 < a) (hmin : 1 ≤ 4*x^14*a) :
    1 + 6*n*(1/(4*x^35))/a + √(7*n/a) ≤ x^36/2 := by
  have h1 : 1 ≤ x := by linarith only [scale_min hx hl]
  have hm : 6*n*(1/(4*x^35))/a ≤ 12*x^21 := by
    field_simp
    linarith only [hn',mul_le_mul_of_nonneg_right hmin (pow_nonneg hx.le 42)]
  have hs : √(7*n/a) ≤ 8*x^28 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,(div_le_iff₀ ha).mpr ?_⟩
    linarith only [hn',mul_le_mul_of_nonneg_right hmin (pow_nonneg hx.le 42),pow_nonneg hx.le 42]
  have hh : 42 ≤ x^8 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/2) (scale_min hx hl) 8]
  linarith only [hm,hs,one_le_pow₀ (n := 28) h1,pow_le_pow_right₀ h1 (show 21 ≤ 28 by decide),
    mul_le_mul_of_nonneg_right hh (pow_nonneg hx.le 28)]

theorem field_bound (hx : 0 < x) {b L : ℝ} (hu : a ≤ b*reach x)
    (hL : 0 < L) (hb : 14^2*16*b ≤ L^2) :
    14*√(a*(8*x^77)) ≤ L*x^36 := by
  have h := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 8*x^77)
  rw [show b*reach x*(8*x^77) = 16*b*x^72 by unfold reach; field_simp; ring] at h
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 14)]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  linarith only [h,mul_le_mul_of_nonneg_right hb (pow_nonneg hx.le 72)]

theorem near_cost (hx : 0 < x) (hl : 50 ≤ x^3) (ha : 0 < a) (hmin : 1 ≤ 4*x^14*a)
    (hu : a ≤ 5*reach x) {n v : ℝ} (hn : n ≤ 2*x^42)
    (hq : v^2/(10*a) ≤ 8*x^77 + π^2*n/(8*(width x a)^2) +
      2*x^42*(n-x^42)*width x a/a^2) (hn0 : 0 ≤ n)
    (he : n-x^42 ≤ v + 126*x^36) : n ≤ x^42 + 160*x^36 := by
  have hπ : π^2 ≤ 10 := by nlinarith only [pi_lt_d4,pi_pos]
  have h₁ : 80*x^77*a ≤ 800*(x^36)^2 := by
    have ht := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 80*x^77)
    refine ht.trans_eq ?_
    unfold reach
    field_simp
    ring
  have h₂ : 10*a*(π^2*n/(8*(width x a)^2)) ≤ 84*(x^36)^2 := by
    have hh : 175 ≤ x^4 := by
      linarith only [mul_le_mul hl (scale_min hx hl) (by norm_num) (by positivity)]
    have hp := mul_le_mul hπ hn hn0 (by norm_num)
    unfold width
    field_simp
    linarith only [hp,pow_nonneg hx.le 42,mul_le_mul_of_nonneg_right
      (mul_le_mul hh hmin (by norm_num) (by positivity)) (pow_nonneg hx.le 42)]
  have h₃ : 10*a*(2*x^42*(n-x^42)*width x a/a^2) = 5/3 * x^36 * (n-x^42) := by
    unfold width
    field_simp
    ring
  have hs := (div_le_iff₀ (by positivity : 0 < 10*a)).mp hq
  by_contra! hc
  have hp : 0 < x^36 := by positivity
  have hm : 34*x^36 < v := by linarith only [hc,he]
  linarith only [hs,h₁,h₂,h₃,sq_nonneg (v - 34*x^36),mul_le_mul_of_nonneg_left he hp.le,
    mul_lt_mul_of_pos_left hm hp,sq_nonneg (x^36)]

end
end W4Ionization.Unconditional.Screening.Refined
