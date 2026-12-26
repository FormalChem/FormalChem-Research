module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Rigidity
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Hessian

@[expose] public section
set_option warningAsError false

/-! Three-dimensional subclusters in the squared-distance convention of LJ8SoundnessKernel. -/

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

open Filter Topology

theorem lj3d_n5_global_minimizer :
    ∃ b c, Box b c ∧ Minimizer (bipyramid b c) ∧
      ∀ X : Config 5, Minimizer X → ∃ σ : Equiv.Perm (Fin 5), Shape (X ∘ σ) b c := by
  obtain ⟨b,c,h⟩ := optimum
  exact ⟨b,c,h.box,optimal_minimizer h,fun _ hx => minimizer_shape h hx⟩

theorem lj3d_n5_fderiv_zero {X : Config 5} (hx : Minimizer X) :
    fderiv ℝ (@ljEnergy 5) X = 0 := by
  have hf : ∀ᶠ Y in 𝓝 X, CollisionFree Y := by
    unfold CollisionFree
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases h : i = j
    · simp [h]
    have hc : ContinuousAt (fun Y : Config 5 => sqDist Y i j) X := by
      unfold sqDist; fun_prop
    exact (continuousAt_const.eventually_lt hc (hx.1 _ _ h)).mono (fun _ hh _ => hh)
  have hm : IsLocalMin (@ljEnergy 5) X := hf.mono (fun Y hy => hx.2 Y hy)
  exact hm.fderiv_eq_zero

theorem lj3d_n5_minimum_interval {X : Config 5} (hx : Minimizer X) :
    -910385241572/10^11 ≤ ljEnergy X ∧ ljEnergy X ≤ -910385241570/10^11 := by
  obtain ⟨Y,hy,he,hm,_⟩ := sorted X hx.1
  have hu := hx.2 _ lj3d_n5_witness.1
  rw [shape_energy (bipyramid_shape ref_box)] at hu
  have hr := region_of_low hy hm (he.le.trans (hu.trans ref_energy.2.le))
  have h : -910385241572/10^11 + 9/10^12 ≤ energy baseRef sideRef ∧
      energy baseRef sideRef ≤ -910385241570/10^11 := by
    norm_num [energy,baseRef,sideRef,axis,ljPair]
  exact ⟨by linarith [h.1,ref_support hr,(variance_bounds hr ref_box).1],hu.trans h.2⟩

end
end Pure3DSubclusters
