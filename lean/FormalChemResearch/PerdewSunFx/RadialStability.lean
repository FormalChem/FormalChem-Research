module

public import FormalChemResearch.PerdewSunFx.Contraction

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis
open Real

/-- The defect of the Chebyshev recurrence is propagated in the
quadratic form invariant under its homogeneous part. -/
@[expose] noncomputable def energy (r x y : ℝ) := x^2+y^2-2*r*x*y

theorem spread {r x y a b c d : ℝ} (hr : |r| ≤ 1) (ha : 0 ≤ a)
    (hx : energy r x y ≤ a^2) (hy : |y| ≤ b) (hd : |d| ≤ c) :
    energy r y (2*r*y-x+d) ≤ (a+c)^2 ∧ |2*r*y-x+d| ≤ b+(a+c) := by
  have h₀ : 0 ≤ 1-r^2 := by
    nlinarith [abs_le.mp hr]
  have hs : (r*y-x)^2 ≤ a^2 := by
    unfold energy at hx
    nlinarith only [hx,mul_nonneg h₀ (sq_nonneg y)]
  have hu : |r*y-x| ≤ a := by
    nlinarith only [sq_abs (r*y-x),hs,ha,abs_nonneg (r*y-x)]
  constructor
  · have h₁ := (le_abs_self ((r*y-x)*d)).trans (by
      rw [abs_mul]
      exact mul_le_mul hu hd (abs_nonneg _) ha : |(r*y-x)*d| ≤ a*c)
    have h₂ := pow_le_pow_left₀ (abs_nonneg d) hd 2
    rw [sq_abs] at h₂
    unfold energy at hx ⊢
    linarith only [hx,h₁,h₂]
  · rw [show 2*r*y-x+d = r*y + (r*y-x+d) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add hu hd)))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg y) hr).trans hy

theorem cosine_step (r : ℝ) (hr : r ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) :
    cos ((n+2:ℕ)*arccos r) = 2*r*cos ((n+1:ℕ)*arccos r)-cos (n*arccos r) := by
  let t := arccos r
  have h := Real.cos_add_cos ((n+2:ℕ)*t) (n*t)
  rw [show ((↑(n+2:ℕ)*t+n*t)/2) = ↑(n+1:ℕ)*t by push_cast;ring,
      show ((↑(n+2:ℕ)*t-n*t)/2) = t by push_cast;ring] at h
  unfold t at h
  rw [cos_arccos hr.1 hr.2] at h
  linarith

end Axis

end FormalChemResearch.PerdewSunFx.D128
