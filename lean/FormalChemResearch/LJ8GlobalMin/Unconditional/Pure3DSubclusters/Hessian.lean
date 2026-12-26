module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Slice
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.SecondDerivative
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Optimum

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

open Filter Topology

theorem smooth_energy {X : Config 5} (h : CollisionFree X) :
    ContDiffAt ℝ 2 (@ljEnergy 5) X := by
  unfold ljEnergy
  apply ContDiffAt.sum
  intro p hp
  have hq : ContDiffAt ℝ 2 (fun Y : Config 5 => sqDist Y p.1 p.2) X := by
    unfold sqDist; fun_prop
  have hi := hq.inv (h _ _ (mem_filter.mp hp).2.ne).ne'
  exact (hi.pow 6).sub (contDiffAt_const.mul (hi.pow 3))

theorem smooth_line (X V : Config 5) : ContDiffAt ℝ 2 (line X V) 0 := by
  change ContDiffAt ℝ 2 (fun t : ℝ => X + t • V) 0
  fun_prop

theorem line_hessian {X : Config 5} (h : CollisionFree X) (V : Config 5) :
    deriv (deriv (ljEnergy ∘ line X V)) 0 =
      fderiv ℝ (fderiv ℝ (@ljEnergy 5)) X V V := by
  have hd (t : ℝ) : HasDerivAt (line X V) V t := by
    have ht := ((hasDerivAt_id' t).smul_const V).const_add X
    rw [one_smul] at ht
    exact ht
  have hs : ContDiffAt ℝ 2 (@ljEnergy 5) (line X V 0) := by
    rw [line_zero]; exact smooth_energy h
  have he : deriv (ljEnergy ∘ line X V) =ᶠ[𝓝 0]
      fun t => fderiv ℝ (@ljEnergy 5) (line X V t) V := by
    filter_upwards [(smooth_line X V).continuousAt.tendsto.eventually
      (hs.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  have hf := ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hd 0)
  rw [he.deriv_eq]
  simpa only [Function.comp_apply, line_zero, map_zero, add_zero] using
    (hf.clm_apply (hasDerivAt_const (0:ℝ) V)).deriv

theorem in_region {b c : ℝ} (h : Box b c) (V : Config 5) :
    ∀ᶠ t in 𝓝 (0:ℝ), Region (line (bipyramid b c) V t) := by
  let X := bipyramid b c
  have hs : Shape X b c := bipyramid_shape h
  have hh (p : Pair) (l u : ℝ) (hl : l < q X p) (hu : q X p < u) :
      ∀ᶠ t in 𝓝 (0:ℝ), l ≤ q (line X V t) p ∧ q (line X V t) p ≤ u := by
    have hf : ContinuousAt (fun t => q (line X V t) p) 0 := by
      simp_rw [q_line]; fun_prop
    exact hf.preimage_mem_nhds (Icc_mem_nhds (by rw [line_zero]; exact hl)
      (by rw [line_zero]; exact hu))
  obtain ⟨_,_,_,_⟩ := h
  have ht := hh tip (24/10) (27/10) (by rw [hs.polar]; unfold axis; linarith)
    (by rw [hs.polar]; unfold axis; linarith)
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ rest,
      9/10 ≤ q (line X V t) p ∧ q (line X V t) p ≤ 108/100 := by
    apply (eventually_all_finite rest.finite_toSet).mpr
    intro p hp
    apply hh <;> rw [hs.other p hp] <;> unfold target <;> split <;> linarith
  filter_upwards [ht,hr] with t ht' hr'
  exact ⟨ht'.1,ht'.2,hr'⟩

theorem slice_positive {b c : ℝ} (h : Optimal b c) (v : Fin 9 → ℝ) (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (@ljEnergy 5)) (bipyramid b c) (velocity v) (velocity v) := by
  let X := bipyramid b c
  let V := velocity v
  have hs : Shape X b c := bipyramid_shape h.box
  have hx : CollisionFree X := (optimal_minimizer h).1
  have hn : ∃ p ∈ rest, rate X V p ≠ 0 := by
    by_contra! hh
    exact hv (slice_injective h.box hh)
  obtain ⟨p,hp,hn⟩ := hn
  have hf : ContDiffAt ℝ 2 (@ljEnergy 5) (line X V 0) := by
    rw [line_zero]; exact smooth_energy hx
  rw [← line_hessian hx]
  apply second_positive (b := q V p) (hf.comp 0 (smooth_line X V)) hn
  filter_upwards [in_region h.box V] with t ht
  have hg : err (line X V t) b c p ^ 2 ≤ variance (line X V t) b c :=
    single_le_sum (f := fun i => err (line X V t) b c i ^ 2) (fun _ _ => sq_nonneg _) hp
  unfold err at hg
  rw [q_line, hs.other p hp, add_sub_cancel_left] at hg
  simp only [Function.comp_apply,line_zero,shape_energy hs]
  exact (add_le_add_right hg _).trans (optimal_support h ht)

/-- Positive definiteness of the actual second Fréchet derivative on a
nine-dimensional affine slice through a global minimum. -/
theorem lj3d_n5_slice_hessian_positive :
    ∃ b c, Box b c ∧ Minimizer (bipyramid b c) ∧
      ∀ v : Fin 9 → ℝ, v ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ (@ljEnergy 5)) (bipyramid b c) (velocity v) (velocity v) := by
  obtain ⟨b,c,h⟩ := optimum
  exact ⟨b,c,h.box,optimal_minimizer h,slice_positive h⟩

end
end Pure3DSubclusters
