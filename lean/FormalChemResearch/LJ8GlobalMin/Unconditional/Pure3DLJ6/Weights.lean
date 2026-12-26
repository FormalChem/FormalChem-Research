module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Scalar

@[expose] public section
set_option warningAsError false

open Pure3DSubclusters
namespace Pure3DLJ6
noncomputable section

def Support (b W C k : ℝ) := ∀ {x w : ℝ}, 0 < x → x ≤ b → w ≤ W →
    (x-1)*w ≤ C*loss x + k*w^2

theorem near {x m C k : ℝ} (hp : 0 < x) (hx : x ≤ m) (hk : 0 < k)
    (hc : 0 < C) (h : (4*k*C)⁻¹ ≤ (m⁻¹ + m⁻¹^2 + m⁻¹^3)^2) (w : ℝ) :
    (x-1)*w ≤ C*loss x + k*w^2 := by
  have ht := loss_scale hp hx h
  have hl := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*k*C by positivity)
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity)] at hl
  apply le_of_mul_le_mul_left _ hk
  linarith only [hl,sq_nonneg (x-1-2*k*w)]

theorem support_of_line {b m W C k : ℝ} (hk : 0 < k) (hc : 0 < C)
    (h : (4*k*C)⁻¹ ≤ (m⁻¹ + m⁻¹^2 + m⁻¹^3)^2) (hm : 2*k*W ≤ m-1)
    (hl : ∀ {x : ℝ}, m ≤ x → x ≤ b → W*(x-1) - k*W^2 ≤ C*loss x) :
    Support b W C k := by
  intro x w hp hb hw
  rcases le_total x m with hx|hx
  · exact near hp hx hk hc h w
  · linarith only [hl hx hb,mul_nonneg (show 0 ≤ x-1-k*(W+w) by
      linarith [mul_le_mul_of_nonneg_left hw hk.le]) (sub_nonneg.mpr hw)]

theorem support_diameter : Support (19/10) (1/3) (2/5) (1/10) := by
  refine support_of_line (m := 109/100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun hx hb => by linarith only [trace_large hx hb])

theorem support_middle : Support (44/25) (1/3) (363/1000) (11/100) := by
  refine support_of_line (m := 109/100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun hx hb => by linarith only [trace_middle hx hb])

theorem support_small : Support (33/20) (1/3) (17/50) (3/25) := by
  refine support_of_line (m := 109/100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun hx hb => by linarith only [trace_small hx hb])

theorem support_five : Support (33/20) (3/10) (61/200) (13/100) := by
  refine support_of_line (m := 109/100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun hx hb => by linarith only [five_short hx hb])

theorem support_five_wide : Support (7/4) (3/10) (13/40) (29/250) := by
  refine support_of_line (m := 43/40) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun hx hb => by linarith only [five_long hx hb])

theorem paired_support {x w : ℝ} (hp : 0 < x) (hx : x ≤ 183/100) (hw : w ≤ 1/3) :
    (x-1)*w ≤ 57/200*loss x + 3/20*w^2 + (w-1/12)^2 ∧
    (x-1)*w ≤ 57/200*loss x + 3/20*w^2 + 1/4*(w+1/6)^2 := by
  rcases le_total x (109/100) with h|h
  · have hh := near hp h (k := 3/20) (C := 57/200) (by norm_num) (by norm_num) (by norm_num) w
    constructor <;> linarith only [hh,sq_nonneg (w-1/12),sq_nonneg (w+1/6)]
  constructor
  · rcases le_total x (8/5) with hl|hl
    · linarith only [paired_first h hl,sq_nonneg (23/10*w - (x-1+1/6))]
    · linarith only [paired_end (by linarith) hx,
        mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ x-1+1/6-23/20*(1/3+w) by linarith)]
  · rcases le_total x (27/20) with hl|hl
    · linarith only [paired_second h hl,sq_nonneg (4/5*w - (x-1-1/12))]
    · linarith only [paired_end hl hx,
        mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ x-1-1/12-2/5*(1/3+w) by linarith)]

end
end Pure3DLJ6
