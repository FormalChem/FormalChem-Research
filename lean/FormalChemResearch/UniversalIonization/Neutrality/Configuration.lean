module

public import FormalChemResearch.UniversalIonization.Neutrality.Cloud

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening.Adaptive
open OAI.CoulombAtom MeasureTheory Universal RealHamiltonian SublinearCoulomb
open scoped Real ENNReal
noncomputable section
set_option maxHeartbeats 1200000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

variable {N Z : ℕ} {B e : ℝ} {ν : Measure Position} [IsFiniteMeasure ν] {F : fermionGraph N}

theorem config_probability (hm : formMass (graphFormVector F) = 1) :
    IsProbabilityMeasure (configLaw F) := by
  have h := config_mass hm
  rw [measureReal_def] at h
  constructor
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    (by simpa only [ENNReal.toReal_one] using h)

theorem offset_mean (hν : BoundedPotential ν B) (hm : formMass (graphFormVector F) = 1)
    (hground : formEnergy Z (graphFormVector F) = E Z N) (hn : Z ≤ N)
    (htrace : e ≤ formKinetic (graphFormVector F) - Z*formNuclear (graphFormVector F) +
      ∫ y, potential ν y ∂marginal F) :
    Integrable (offset ν) (configLaw F) ∧
      (∫ X, offset ν X ∂configLaw F) ≤ Coherent.discrepancy (E Z Z) e (cross ν ν/2) := by
  obtain ⟨hi,he⟩ := config_one F (potential_measurable ν) (potential_integrable hν)
  have hr := repulsion_int F
  have hc := integrable_const (μ := configLaw F) (cross ν ν/2)
  refine ⟨(hr.add hc).sub hi,?_⟩
  unfold offset Coherent.discrepancy
  rw [integral_sub (hr.fun_add hc) hi,integral_add hr hc,he,integral_const,smul_eq_mul,
    config_mass hm,one_mul,repulsion_mean]
  rw [formEnergy_parts] at hground
  linarith only [hground,htrace,Slater.energy_antitone Z hn]

-- A concrete constructor for all fields of ConfigurationInput. The
-- remaining one-particle lower bound is stated on the physical marginal.
theorem configuration (hz : 1 ≤ Z) (hn : Z ≤ N)
    (hm : formMass (graphFormVector F) = 1) (hg : formEnergy Z (graphFormVector F) = E Z N)
    (ha : formNuclear (graphFormVector F) ≤ 4*(Z:ℝ)^((4:ℝ)/3))
    (hν : BoundedPotential ν B) {ρ : Position → ℝ} (hi : Integrable ρ)
    (hp : ∀ y, 0 ≤ ρ y) (he : ν = fromDensity ρ)
    (hρ : ∀ᵐ z ∂volume, ρ z ≤ Coherent.tfDensity * (Z/‖z‖) * √(Z/‖z‖))
    (htrace : e ≤ formKinetic (graphFormVector F) - Z*formNuclear (graphFormVector F) +
      ∫ y, potential ν y ∂marginal F) :
    ∃ c : ConfigurationInput (configLaw F) Z N (Coherent.discrepancy (E Z Z) e (cross ν ν/2)),
      c.D = fun X => D (cloud Z X) ν := by
  have hz' : 0 < (Z:ℝ) := Nat.cast_pos.mpr hz
  let r := fun X : Configuration N => fun i => ‖X i‖
  let m := fun X : Configuration N => fun i => loss Z ν (X i)
  have hpos : ∀ᵐ X ∂configLaw F, ∀ i, 0 < r X i :=
    (config_ae F).mono fun _ h i => norm_pos_iff.mpr (h.1 i)
  have hden : ∀ᵐ X ∂configLaw F, ∀ i, m X i ≤ mismatchCap Z (r X i) :=
    (config_ae F).mono fun _ h i => loss_le hz' hν hi hp he hρ (h.1 i)
  have hnew : ∀ᵐ X ∂configLaw F, D (cloud Z X) ν ≤ offset ν X + shellCost Z (r X) (m X) :=
    (config_ae F).mono fun _ h => cloud_newton hz' hν h.1 h.2
  have hnn : ∀ X : Configuration N, 0 ≤ D (cloud Z X) ν :=
    fun X => signed_positive ((cloud_bound hz' X).finite hν)
  obtain ⟨hoff,hmean⟩ := offset_mean hν hm hg hn htrace
  obtain ⟨hint,heq⟩ := config_one F (g := fun y => 1/‖y‖) (by fun_prop) (marginal_attraction F).1
  have hA : Integrable (fun X => attraction (r X)) (configLaw F) := hint
  refine ⟨⟨r,m,offset ν,fun X => D (cloud Z X) ν,hpos,hden,hnew,ae_of_all _ hnn,
    ?_,hoff,hA,heq.trans_le ((marginal_attraction F).2.trans_le ha),hmean⟩,rfl⟩
  have hroot := root_moment (hA.const_mul ((Z:ℝ)*N)) (by
    filter_upwards [hpos] with X hX
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => one_div_nonneg.mpr (hX i).le))
  have hj := (hroot.1.integrable (by norm_num)).const_mul rate
  refine (hoff.fun_add (hA.fun_add hj)).mono_nonneg (cloud_meas hz' hν).aestronglyMeasurable
    (ae_of_all _ hnn) ?_
  filter_upwards [hpos,hden,hnew] with X hr hd hu
  exact hu.trans (add_le_add le_rfl (configuration_bound hz' hr hd))

end
end AtomicIonization.Unconditional.Screening.Adaptive
