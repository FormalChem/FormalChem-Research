module

public import FormalChemResearch.UniversalIonization.Far
public import FormalChemResearch.UniversalIonization.Near
public import FormalChemResearch.UniversalIonization.Estimates

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening.Refined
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
  exact UniversalIonization.far_cost (by linarith only [scale_min hx hl]) hl hr hu hd

-- A trial bound on every layer test propagates inward by adding one annulus.
theorem inward {x z R : ℝ} (_hx : 0 < x) (_hz : 0 ≤ z)
    {P : ℝ → ℝ → Prop} {D : ℝ → ℝ}
    (cap : ∀ u, 0 < u → u ≤ R → D u ≤ z)
    (cost : ∀ u w, 0 < u → u ≤ R → P u w →
      w*u^3 ≤ 82 * budget x ^ 2 + 13/60 * (D u*u)^2)
    (step : ∀ u w, 0 < u → u ≤ R → P u w →
      P (19*u/20) (w + D u^2 * (1/(19*u/20) - 1/u)))
    (pos : ∀ u, 0 < u → u ≤ R → 0 ≤ D u)
    {w : ℝ} (hr : 0 < r) (hu : r ≤ R) (hp : P r w) :
    w*r^3 ≤ 360 * budget x^2 := by
  refine UniversalIonization.tower (fun u h₁ h₂ => ⟨pos u h₁ h₂, cap u h₁ h₂⟩)
    cost ?_ hr hu hp
  intro u s h₁ h₂ hP
  rw [show 19/20*u = 19*u/20 by ring, show 20/(19*u) = 1/(19*u/20) by ring]
  exact step u s h₁ h₂ hP

theorem far_tail (hx : 0 < x) {D : ℝ} (hd : D^2 * (1/(2*reach x/3) - 1/reach x) *
    (2*reach x/3)^3 ≤ 360 * budget x^2) : D ≤ 50*x^36 := by
  have hr := reach_pos hx
  have he : budget x = reach x * x^36 := by unfold reach budget; field_simp
  rw [he] at hd
  exact UniversalIonization.far_tail hr (by positivity) hd

theorem exterior_errors (_hx : 0 < x) (hl : 50 ≤ x^3)
    {n : ℝ} (_hn : 0 ≤ n) (hn' : n ≤ 2*x^42) (ha : 0 < a) (hmin : 1 ≤ 4*x^14*a) :
    1 + 6*n*(1/(4*x^35))/a + √(7*n/a) ≤ x^36/2 := by
  exact UniversalIonization.exterior_errors hl hn' ha hmin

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
  have hv : v^2 ≤ 800*(x^36)^2 + 84*(x^36)^2 + 5/3*x^36*(n-x^42) := by
    linarith only [hs,h₁,h₂,h₃]
  linarith only [UniversalIonization.near_bound (by positivity) hv he]

end
end AtomicIonization.Unconditional.Screening.Refined
