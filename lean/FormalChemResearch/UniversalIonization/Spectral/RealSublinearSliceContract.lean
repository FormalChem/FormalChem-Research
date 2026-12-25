module

public import FormalChemResearch.UniversalIonization.Spectral.RealPauliOccupation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Occupation
open MeasureTheory Filter OAI.CoulombAtom
open scoped Topology InnerProductSpace ContDiff
noncomputable section

set_option maxHeartbeats 1300000
variable {N n : ℕ}

/-- Combining spin components respects their almost everywhere equivalence classes. -/
theorem joint_memLp {f : Spins N → Configuration N → ℂ}
    (h : ∀ s, MemLp (f s) 2) : MemLp (joint f) 2 (sitesMeasure N) := by
  let g := fun s => (h s).aestronglyMeasurable.mk (f s)
  have hm : Measurable (Function.uncurry g) :=
    measurable_from_prod_countable_right fun s => (h s).aestronglyMeasurable.measurable_mk
  have hh : MemLp (Function.uncurry g) 2 (Measure.count.prod volume) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    apply (integrable_prod_iff (hm.aestronglyMeasurable.norm.pow 2)).mpr
    refine ⟨Measure.ae_count_iff.mpr fun s => ?_,integrable_count_iff.mpr Summable.of_finite⟩
    exact ((h s).ae_eq (h s).aestronglyMeasurable.ae_eq_mk).norm.integrable_sq
  have he : Function.uncurry g =ᵐ[Measure.count.prod volume] Function.uncurry f := by
    have he' := ae_all_iff.mpr fun s => (h s).aestronglyMeasurable.ae_eq_mk
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae he'] with z hz using (hz z.1).symm
  exact (hh.ae_eq he).comp_measurePreserving (splitSite_mp N)

theorem chopped_memLp {u : FormVector (n+1)} (hu : SobolevFermion u) (i : Fin (n+1)) :
    MemLp (chopped i u) 2 (siteMeasure.prod (sitesMeasure n)) :=
  (joint_memLp hu.1).comp_measurePreserving (splitParticle_mp i).symm

theorem slice_memLp {u : FormVector (n+1)} (hu : SobolevFermion u) (i : Fin (n+1))
    (e : TailL2 n) : MemLp (slice i u e) 2 siteMeasure :=
  OAI.Coulomb.fiberContract_memLp (Lp.memLp e) (chopped_memLp hu i)

theorem chopped_tendsto {u : FormVector (n+1)} {v : ℕ → FormVector (n+1)}
    (hu : SobolevFermion u) (hv : ∀ k, SobolevFermion (v k)) (h : StrongH1 v u)
    (i : Fin (n+1)) :
    Tendsto (fun k => (chopped_memLp (hv k) i).toLp _) atTop
      (𝓝 ((chopped_memLp hu i).toLp _)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun k => ‖(chopped_memLp (hv k) i).toLp _ -
      (chopped_memLp hu i).toLp _‖^2) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.univ : Finset (Spins (n+1))) fun s _ => h.1 s
    rw [Finset.sum_const_zero] at hs
    apply hs.congr
    intro k
    rw [← MemLp.toLp_sub,OAI.Coulomb.norm_toLp_sq_complex]
    let g := fun z => ‖joint (v k).value z - joint u.value z‖^2
    have hg : Integrable g (sitesMeasure (n+1)) :=
      ((joint_memLp (hv k).1).sub (joint_memLp hu.1)).norm.integrable_sq
    exact (site_integral hg).symm.trans ((splitParticle_mp i).symm.integral_comp' g).symm
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

theorem slice_pair_tendsto {u : FormVector (n+1)} {v : ℕ → FormVector (n+1)}
    (hu : SobolevFermion u) (hv : ∀ k, SobolevFermion (v k)) (h : StrongH1 v u)
    (i : Fin (n+1)) {η : Site → ℂ} (hη : MemLp η 2 siteMeasure) (e : TailL2 n) :
    Tendsto (fun k => ∫ z, star (η z) * slice i (v k) e z ∂siteMeasure) atTop
      (𝓝 (∫ z, star (η z) * slice i u e z ∂siteMeasure)) := by
  have hm := OAI.Coulomb.tensorPair_memLp hη (Lp.memLp e)
  have he {w : FormVector (n+1)} (hw : SobolevFermion w) :
      ⟪hm.toLp _, (chopped_memLp hw i).toLp _⟫_ℂ =
        ∫ z, star (η z) * slice i w e z ∂siteMeasure :=
    (OAI.Coulomb.inner_toLp_complex hm _).trans
      (OAI.Coulomb.integral_tensorPair hη (Lp.memLp e) (chopped_memLp hw i))
  rw [← he hu]
  exact ((tendsto_const_nhds (x := hm.toLp _)).inner (𝕜 := ℂ) (chopped_tendsto hu hv h i)).congr (fun k => he (hv k))

/-- The compactly supported test function suffices for integration by parts. -/
theorem mollified_sobolev {u : FormVector N} (hu : SobolevFermion u) (m : ℕ) :
    SobolevFermion (mollifyFermion m u) := by
  have hf (s) := (mollify_contraction m (hu.1 s)).1
  have hg (s i a) := (mollify_contraction m (hu.2.1 s i a)).1
  refine ⟨hf,hg,?_,fun π s => Eventually.of_forall (mollifyFermion_antisymmetric m hu π s)⟩
  intro s i a φ hφ hc
  let f := (mollifyFermion m u).value s
  let g := fun x => (φ x : ℂ)
  let d := direction i a
  have hdf : MemLp (fun x => fderiv ℝ f x d) 2 := by
    simp only [f,d,mollifyFermion_derivative m hu]
    exact hg s i a
  have hdg : MemLp (fun x => fderiv ℝ g x d) 2 := by
    simp only [g,smooth_complex_ofReal_derivative hφ]
    exact test_deriv_memLp hφ hc d
  have hfg : MemLp f 2 := hf s
  have hg' : MemLp g 2 := test_memLp hφ hc
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hdf.integrable_mul hg') (hfg.integrable_mul hdg) (hfg.integrable_mul hg')
    (fun x _ => (mollifyFermion_smooth m hu s).differentiable (by simp) x)
    (fun x _ => (Complex.ofRealCLM.contDiff.comp hφ).differentiable (by simp) x)
  simpa only [f,g,d,smooth_complex_ofReal_derivative hφ,mollifyFermion_derivative m hu] using hh

theorem finite_slice_pauli_sobolev {ι : Type} {u : FormVector (n+1)}
    (hu : SobolevFermion u) (i : Fin (n+1))
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι)
    {η : Site → ℂ} (hη : MemLp η 2 siteMeasure) (hn : (∫ z, ‖η z‖^2 ∂siteMeasure) = 1) :
    ∑ m ∈ s, ‖∫ z, star (η z) * slice i u (e m) z ∂siteMeasure‖^2 ≤
      formMass u / ((n+1 : ℕ) : ℝ) := by
  have hv := mollified_sobolev hu
  have h := mollifyFermion_strongH1 hu
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetSum s fun m _ => (slice_pair_tendsto hu hv h i hη (e m)).norm.pow 2)
    ((h.mass hv hu).div_const _) (Eventually.of_forall fun k =>
      finite_slice_pauli (hv k) (fun σ => (mollifyFermion_smooth k hu σ).continuous) i he s hη hn)

theorem finite_slice_pauli_graph {ι : Type} (F : fermionGraph (n+1)) (i : Fin (n+1))
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι)
    {η : Site → ℂ} (hη : MemLp η 2 siteMeasure) (hn : (∫ z, ‖η z‖^2 ∂siteMeasure) = 1) :
    ∑ m ∈ s, ‖∫ z, star (η z) * slice i (graphFormVector F) (e m) z ∂siteMeasure‖^2 ≤
      formMass (graphFormVector F) / ((n+1 : ℕ) : ℝ) :=
  finite_slice_pauli_sobolev (graphFormVector_sobolev F) i he s hη hn

end
end AtomicIonization.Unconditional.Occupation
