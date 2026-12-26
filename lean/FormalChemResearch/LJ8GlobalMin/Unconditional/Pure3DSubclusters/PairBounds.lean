module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Diameter

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

def slope (b : ℝ) := 6*(b⁻¹^4 - b⁻¹^7)
def T (u v : ℝ) := u*v^3 + u^2*v^2 + u^3*v
def H (u v : ℝ) := 3*u*v^4 + 2*u^2*v^3 + u^3*v^2

theorem expansion {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    ljPair x = ljPair b + slope b * (x-b) +
      (T x⁻¹ b⁻¹ ^2 + 2*(b⁻¹^3-1)*H x⁻¹ b⁻¹) * (x-b)^2 := by
  unfold ljPair slope T H
  field_simp
  ring

theorem H_upper {x b l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hx : l ≤ x) (hb : m ≤ b) : H x⁻¹ b⁻¹ ≤ H l⁻¹ m⁻¹ := by
  have hx' := hl.trans_le hx
  have hb' := hm.trans_le hb
  have h := inv_anti₀ hl hx
  have h' := inv_anti₀ hm hb
  unfold H
  gcongr

theorem short_support {x b : ℝ} (hx : 9/10 ≤ x) (hx' : x ≤ 108/100)
    (hb : 99/100 ≤ b) (hb' : b ≤ 101/100) :
    ljPair b + slope b * (x-b) + 5 * (x-b)^2 ≤ ljPair x := by
  have px : 0 < x := by linarith
  have pb : 0 < b := by linarith
  have ht : 5/2 ≤ T x⁻¹ b⁻¹ := by
    refine le_trans (b := T (108/100)⁻¹ (101/100)⁻¹) (by norm_num [T]) ?_
    have h := inv_anti₀ px hx'
    have h' := inv_anti₀ pb hb'
    unfold T
    gcongr
  have hh : H x⁻¹ b⁻¹ ≤ 8 := (H_upper (by norm_num) (by norm_num) hx hb).trans
    (by norm_num [H])
  have hv : -(1/25) ≤ b⁻¹^3-1 := by
    linarith [pow_le_pow_left₀ (by norm_num) (inv_anti₀ pb hb') 3]
  have hc : 5 ≤ T x⁻¹ b⁻¹ ^2 + 2*(b⁻¹^3-1)*H x⁻¹ b⁻¹ := by
    linarith [pow_le_pow_left₀ (by norm_num) ht 2, mul_le_mul_of_nonneg_right hv
      (show 0 ≤ H x⁻¹ b⁻¹ by unfold H; positivity)]
  rw [expansion px pb]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) _

theorem long_support {x d : ℝ} (hx : 24/10 ≤ x) (hd : 26/10 ≤ d) :
    ljPair d + slope d * (x-d) - 1/5 * (x-d)^2 ≤ ljPair x := by
  have px : 0 < x := by linarith
  have pd : 0 < d := by linarith
  have hh : H x⁻¹ d⁻¹ ≤ 1/10 := (H_upper (by norm_num) (by norm_num) hx hd).trans
    (by norm_num [H])
  have hc : -(1/5) ≤ T x⁻¹ d⁻¹ ^2 + 2*(d⁻¹^3-1)*H x⁻¹ d⁻¹ := by
    linarith [sq_nonneg (T x⁻¹ d⁻¹), show 0 ≤ d⁻¹^3 * H x⁻¹ d⁻¹ by unfold H; positivity]
  rw [expansion px pd]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (x-d))]

theorem slope_bounds {d : ℝ} (hd : 26/10 ≤ d) (hd' : d ≤ 27/10) :
    9/100 ≤ slope d ∧ slope d ≤ 15/100 := by
  have pd : 0 < d := by linarith
  have h := inv_anti₀ pd hd'
  have h' := inv_anti₀ (by norm_num) hd
  unfold slope
  constructor
  · linarith [pow_le_pow_left₀ (by norm_num) h 4, pow_le_pow_left₀ (by positivity) h' 7]
  · linarith [pow_le_pow_left₀ (by positivity) h' 4, show 0 ≤ d⁻¹^7 by positivity]

theorem perturb {x b r ε : ℝ} (hx : 9/10 ≤ x) (hx' : x ≤ 108/100)
    (hb : 99/100 ≤ b) (hb' : b ≤ 101/100) (h : (slope b - r)^2 ≤ ε) :
    ljPair b + r * (x-b) + 4 * (x-b)^2 - ε ≤ ljPair x := by
  linarith [short_support hx hx' hb hb', sq_nonneg (x-b+(slope b-r)/2), sq_nonneg (slope b-r)]

end
end Pure3DSubclusters
