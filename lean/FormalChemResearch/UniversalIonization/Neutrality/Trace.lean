module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearRadialHartree

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening.Adaptive
open MeasureTheory Filter Slater Universal OAI.CoulombAtom Occupation
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000
attribute [local irreducible] graphComponent graphFormVector fermionGraph

-- Signed convention. It suffices to control finite contractive spin
-- frames, with no many-body Hamiltonian in this spectral condition.
def FrameLower (Z : ℕ) (ν : Measure Position) (e : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (u : Fin 2 → ι → Orbital),
    (∀ s i, Regular (u s i)) → (∀ s, Contractive (u s)) →
    e ≤ frameT u - Z*(∫ y, frameDensity u y/‖y‖) +
      ∫ y, potential ν y ∂fromDensity (frameDensity u)

theorem trace_on_graph {Z N : ℕ} {ν : Measure Position} [IsFiniteMeasure ν]
    {B e : ℝ} (hν : BoundedPotential ν B) (ht : FrameLower Z ν e)
    {F : fermionGraph N} (hn : 1 ≤ N) (hm : formMass (graphFormVector F) = 1) :
    e ≤ formKinetic (graphFormVector F) - Z*formNuclear (graphFormVector F) +
      ∫ y, potential ν y ∂marginal F := by
  cases N with
  | zero => omega
  | succ m =>
    obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℂ (TailL2 m)
    have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    have : MeasureTheory.IsSeparable (sitesMeasure m) := isSeparable_of_sigmaFinite (sitesMeasure m)
    have : SecondCountableTopology (TailL2 m) := Lp.SecondCountableTopology
    have : Countable w := OAI.Coulomb.orthonormal_subtype_countable (hb ▸ b.orthonormal)
    obtain ⟨S,_,hS⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset w)
    let p : Position → ℝ := fun _ => 1
    let u := fun k => graphTrial F b p (S k)
    have hp : LipschitzWith 0 p := LipschitzWith.const _
    have hq (y : Position) : p y ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    have hu k := graphTrial_reg F b hp hq (S k)
    have hle (k : ℕ) : frameDensity (u k) ≤ᵐ[volume] graphDensity F := by
      simpa only [p,one_pow,one_mul] using graphTrial_density_le F b p (S k)
    have hd : ∀ᵐ y, Tendsto (fun k => frameDensity (u k) y) atTop (𝓝 (graphDensity F y)) := by
      filter_upwards [graphTrial_density_limit F b p] with y hy
      simpa only [Function.comp_def,u,p,one_pow,one_mul] using hy.comp hS
    have hT : Tendsto (fun k => frameT (u k)) atTop (𝓝 (formKinetic (graphFormVector F))) := by
      simpa only [Function.comp_def,u,p,localKinetic_one] using (graphTrial_kinetic F b hp hq).comp hS
    have hi := graphDensity_integrable F
    have hg := graphDensity_nonneg F
    have ha := (marginal_attraction F).1
    rw [← graphDensity_marginal F,fromDensity_int hi hg] at ha
    simp only [mul_one_div] at ha
    have hA : Tendsto (fun k => ∫ y, frameDensity (u k) y/‖y‖) atTop
        (𝓝 (formNuclear (graphFormVector F))) := by
      rw [← (marginal_attraction F).2,Screening.attraction,← graphDensity_marginal F,
        fromDensity_integral hi hg]
      simp only [mul_one_div]
      refine tendsto_integral_of_dominated_convergence (fun y => graphDensity F y/‖y‖)
        (fun k => ?_) ha (fun k => ?_) ?_
      · simp only [div_eq_mul_inv]
        exact (frame_integrable (hu k)).aestronglyMeasurable.mul
          (show Measurable (fun y : Space => ‖y‖⁻¹) by fun_prop).aestronglyMeasurable
      · filter_upwards [hle k] with y hy
        rw [Real.norm_of_nonneg (div_nonneg (frame_nonneg _ _) (norm_nonneg _))]
        exact div_le_div_of_nonneg_right hy (norm_nonneg y)
      filter_upwards [hd] with y hy using hy.div_const _
    refine ge_of_tendsto' ((hT.sub (hA.const_mul (Z:ℝ))).add_const _) fun k => ?_
    refine (ht (u k) (hu k) (graphTrial_contractive F hm b hp hq (S k))).trans
      (add_le_add le_rfl ?_)
    have hj := frame_integrable (hu k)
    have hnn := frame_nonneg (u k)
    have := fromDensity_finite hj hnn
    rw [← graphDensity_marginal F,fromDensity_integral hi hg,fromDensity_integral hj hnn]
    have hi' := (fromDensity_int hi hg (potential ν)).mp
      (by rw [graphDensity_marginal]; exact potential_integrable hν)
    refine integral_mono_ae ((fromDensity_int hj hnn _).mp (potential_integrable hν)) hi' ?_
    filter_upwards [hle k] with y hy using mul_le_mul_of_nonneg_right hy (potential_nonneg _ _)

end
end AtomicIonization.Unconditional.Screening.Adaptive
