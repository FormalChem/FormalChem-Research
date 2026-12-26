module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Slice
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Rigidity

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset Filter Topology
namespace Pure3DLJ6
noncomputable section

theorem smooth_energy {X : Config 6} (h : CollisionFree X) :
    ContDiffAt ℝ 2 (@ljEnergy 6) X := by
  unfold ljEnergy
  apply ContDiffAt.sum
  intro p hp
  have hq : ContDiffAt ℝ 2 (fun Y : Config 6 => sqDist Y p.1 p.2) X := by
    unfold sqDist; fun_prop
  have hi := hq.inv (h _ _ (mem_filter.mp hp).2.ne).ne'
  exact (hi.pow 6).sub (contDiffAt_const.mul (hi.pow 3))

theorem smooth_line (X V : Config 6) : ContDiffAt ℝ 2 (line X V) 0 := by
  unfold line; fun_prop

theorem line_hessian {X : Config 6} (h : CollisionFree X) (V : Config 6) :
    deriv (deriv (ljEnergy ∘ line X V)) 0 =
      fderiv ℝ (fderiv ℝ (@ljEnergy 6)) X V V := by
  have hd (t : ℝ) : HasDerivAt (line X V) V t := by
    have ht := ((hasDerivAt_id' t).smul_const V).const_add X
    rw [one_smul] at ht
    exact ht
  have hs : ContDiffAt ℝ 2 (@ljEnergy 6) (line X V 0) := by
    rw [line_zero]; exact smooth_energy h
  have he : deriv (ljEnergy ∘ line X V) =ᶠ[𝓝 0]
      fun t => fderiv ℝ (@ljEnergy 6) (line X V t) V := by
    filter_upwards [(smooth_line X V).continuousAt.tendsto.eventually
      (hs.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  have hf := ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hd 0)
  rw [he.deriv_eq]
  simpa only [Function.comp_apply,line_zero,map_zero,add_zero] using
    (hf.clm_apply (hasDerivAt_const (0:ℝ) V)).deriv

theorem in_region (V : Config 6) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Region (line octahedron V t) := by
  have hq (p : Pair) : ContinuousAt (fun t => q (line octahedron V t) p) 0 := by
    simp_rw [q_line]; fun_prop
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), CollisionFree (line octahedron V t) := by
    unfold CollisionFree
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases h : i = j
    · simp [h]
    have hh : 0 < q (line octahedron V 0) (i,j) := by
      rw [line_zero]; exact lj3d_n6_witness.1 i j h
    exact (continuousAt_const.eventually_lt (hq (i,j)) hh).mono (fun _ ht _ => ht)
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ axes, 8/5 ≤ q (line octahedron V t) p := by
    apply (eventually_all_finite axes.finite_toSet).mpr
    intro p hp
    refine (continuousAt_const.eventually_lt (hq p) ?_).mono (fun _ hx => hx.le)
    rw [line_zero,octahedron_shape.long p hp]
    linarith [s_bounds.1]
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ sides, q (line octahedron V t) p ≤ 69/50 := by
    apply (eventually_all_finite sides.finite_toSet).mpr
    intro p hp
    refine ((hq p).eventually_lt continuousAt_const ?_).mono (fun _ hx => hx.le)
    rw [line_zero,octahedron_shape.short p hp]
    linarith [s_bounds.2]
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ sides, err (line octahedron V t) p ^ 2 ≤ 1/100 := by
    apply (eventually_all_finite sides.finite_toSet).mpr
    intro p hp
    have hc : ContinuousAt (fun t => err (line octahedron V t) p ^ 2) 0 :=
      ((hq p).sub continuousAt_const).pow 2
    refine (hc.eventually_lt continuousAt_const ?_).mono (fun _ hx => hx.le)
    norm_num [line_zero,err,octahedron_shape.short p hp]
  filter_upwards [hf,hl,hs,hd] with t ht hx hy hz
  refine ⟨ht,hx,hy,(sum_le_sum hz).trans ?_⟩
  norm_num [show sides.card = 12 by decide]

/-- Positive definiteness on the twelve-dimensional rigid-motion slice,
evaluated with the ambient second Fréchet derivative. -/
theorem lj3d_n6_slice_hessian_positive (v : Slice) (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (@ljEnergy 6)) octahedron (velocity v) (velocity v) := by
  let V := velocity v
  have hn : ∃ p ∈ sides, rate octahedron V p ≠ 0 := by
    by_contra! hh
    exact hv (slice_rigid hh)
  obtain ⟨p,hp,hr⟩ := hn
  have hf : ContDiffAt ℝ 2 (@ljEnergy 6) (line octahedron V 0) := by
    rw [line_zero]; exact smooth_energy lj3d_n6_witness.1
  rw [← line_hessian lj3d_n6_witness.1]
  apply second_positive (a := rate octahedron V p / 2) (b := q V p / 2)
    (hf.comp 0 (smooth_line octahedron V)) (div_ne_zero hr (by norm_num))
  filter_upwards [in_region V] with t ht
  have hg : err (line octahedron V t) p ^ 2 ≤ variance (line octahedron V t) :=
    single_le_sum (f := fun i => err (line octahedron V t) i ^ 2) (fun _ _ => sq_nonneg _) hp
  unfold err at hg
  rw [q_line,octahedron_shape.short p hp] at hg
  simp only [Function.comp_apply,line_zero,lj3d_n6_witness.2]
  change -3267/257 + (t*(rate octahedron V p/2+t*(q V p/2)))^2 ≤ ljEnergy (line octahedron V t)
  linarith only [hg,support ht]

end
end Pure3DLJ6
