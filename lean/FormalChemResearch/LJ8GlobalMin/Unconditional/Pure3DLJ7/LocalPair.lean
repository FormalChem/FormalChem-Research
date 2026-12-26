module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Witness

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters
namespace Pure3DLJ7
noncomputable section

def T (u v : ℝ) := u*v^3 + u^2*v^2 + u^3*v
def H (u v : ℝ) := 3*u*v^4 + 2*u^2*v^3 + u^3*v^2

theorem expansion {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    ljPair x = ljPair b + Pure3DSubclusters.slope b * (x-b) +
      (T x⁻¹ b⁻¹ ^2 + 2*(b⁻¹^3-1)*H x⁻¹ b⁻¹) * (x-b)^2 := by
  unfold ljPair Pure3DSubclusters.slope T H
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


def Short (x : ℝ) := 49/50 ≤ x ∧ x ≤ 21/20
def Long (x : ℝ) := 26/10 ≤ x ∧ x ≤ 27/10

theorem short_cost {x b : ℝ} (hx : Short x) (hb : Short b) :
    ljPair b + Pure3DSubclusters.slope b * (x-b) + 4 * (x-b)^2 ≤ ljPair x := by
  have px : 0 < x := by linarith [hx.1]
  have pb : 0 < b := by linarith [hb.1]
  have ht : 123/50 ≤ T x⁻¹ b⁻¹ := by
    refine le_trans (b := T (21/20)⁻¹ (21/20)⁻¹) (by norm_num [T]) ?_
    have h := inv_anti₀ px hx.2
    have h' := inv_anti₀ pb hb.2
    unfold T
    gcongr
  have hh : H x⁻¹ b⁻¹ ≤ 67/10 :=
    (H_upper (by norm_num) (by norm_num) hx.1 hb.1).trans (by norm_num [H])
  have hv : -(7/50) ≤ b⁻¹^3-1 := by
    linarith [pow_le_pow_left₀ (by norm_num) (inv_anti₀ pb hb.2) 3]
  have hc : 4 ≤ T x⁻¹ b⁻¹ ^2 + 2*(b⁻¹^3-1)*H x⁻¹ b⁻¹ := by
    linarith only [hh,pow_le_pow_left₀ (by norm_num) ht 2, mul_le_mul_of_nonneg_right hv
      (show 0 ≤ H x⁻¹ b⁻¹ by unfold H; positivity)]
  rw [expansion px pb]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) _

theorem short_slope {x : ℝ} (hx : Short x) : -9/20 ≤ Pure3DSubclusters.slope x := by
  have hx' : 0 < x := by linarith [hx.1]
  have he : Pure3DSubclusters.slope x = 6*(x^3-1)/x^7 := by unfold Pure3DSubclusters.slope; field_simp
  rw [he,le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) hx.1 3,pow_le_pow_left₀ (by norm_num) hx.1 7]

theorem short_edge {x y p z d : ℝ} (hx : Short x) (hy : Short y) (hd : 0 ≤ d)
    (he : y-x = 2*p+z) (hz : z^2 ≤ 1/10000*d) :
    ljPair x + Pure3DSubclusters.slope x * (y-x-d) + (14*p^2 - d/2) ≤ ljPair y := by
  linarith only [short_cost hy hx,mul_le_mul_of_nonneg_right (short_slope hx) hd,
    congrArg (fun t => t^2) he,hz,hd,sq_nonneg (p+4*z)]

theorem long_edge {x y p z d : ℝ} (hx : Long x) (hy : Long y) (hd : 0 ≤ d)
    (he : y-x = 2*p+z) (hz : z^2 ≤ 1/10000*d) :
    ljPair x + Pure3DSubclusters.slope x * (y-x-d) + -2*p^2 ≤ ljPair y := by
  have hs := long_support (show 24/10 ≤ y by linarith [hy.1]) hx.1
  linarith only [hs,mul_le_mul_of_nonneg_right (slope_bounds hx.1 hx.2).1 hd,
    congrArg (fun t => t^2) he,hz,hd,sq_nonneg (2*p-z),sq_nonneg p]

end
end Pure3DLJ7
