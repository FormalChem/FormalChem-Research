module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Simplex

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

open Filter Topology

theorem second_nonneg {f : ℝ → ℝ} (hf : ContinuousAt f 0) (hm : IsLocalMin f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! hn
  have hx := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hf
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm,hx] with t ht hu
    exact le_antisymm hu ht
  have h := he.deriv.deriv_eq
  rw [deriv_const',deriv_const'] at h
  exact hn.ne h

theorem second_positive {f : ℝ → ℝ} {a b : ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (ha : a ≠ 0) (hm : ∀ᶠ t in 𝓝 (0:ℝ), f 0 + (t*(a+t*b))^2 ≤ f t) :
    0 < deriv (deriv f) 0 := by
  let c := a^2/2
  have hc : 0 < c := by unfold c; positivity
  have hl : ∀ᶠ t in 𝓝 (0:ℝ), c < (a+t*b)^2 :=
    continuousAt_const.eventually_lt (by fun_prop) (by simp; unfold c; linarith [sq_pos_of_ne_zero ha])
  let g (t : ℝ) := c*t^2
  have hg (t : ℝ) : HasDerivAt g (2*c*t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul c using 1
    norm_num; ring
  have hmin : IsLocalMin (f-g) 0 := by
    filter_upwards [hm,hl] with t ht hu
    simp only [Pi.sub_apply,g,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,sub_zero]
    linarith only [ht,mul_le_mul_of_nonneg_right hu.le (sq_nonneg t)]
  have h2 := second_nonneg (hf.continuousAt.sub (hg 0).continuousAt) hmin
  have he : deriv (f-g) =ᶠ[𝓝 0] deriv f - (fun t => 2*c*t) := by
    filter_upwards [hf.eventually (by simp)] with t ht
    rw [deriv_sub (ht.differentiableAt (by norm_num)) (hg t).differentiableAt, (hg t).deriv]
    rfl
  have hd : DifferentiableAt ℝ (deriv f) 0 :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hk := (hasDerivAt_id' (0:ℝ)).const_mul (2*c)
  rw [he.deriv_eq, deriv_sub hd hk.differentiableAt, hk.deriv] at h2
  linarith

end
end Pure3DSubclusters
