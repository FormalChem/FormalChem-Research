module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearRadialMass
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearGaussian

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening
open Universal MeasureTheory Rotation SublinearCoulomb
noncomputable section
set_option maxHeartbeats 1200000

def potential (μ : Measure Position) (x : Position) := ∫ y, 1 / ‖y-x‖ ∂μ

theorem potential_nonneg (μ : Measure Position) (x : Position) : 0 ≤ potential μ x :=
  integral_nonneg fun _ => by positivity

def kernel (p : Position × Position) := 1 / ‖p.1-p.2‖

structure BoundedPotential (μ : Measure Position) (C : ℝ) : Prop where
  diffuse : ∀ x, ∀ᵐ y ∂μ, y ≠ x
  integrable : ∀ x, Integrable (fun y => 1 / ‖y-x‖) μ
  bound : ∀ x, potential μ x ≤ C

variable {μ ν : Measure Position} {A B : ℝ}

theorem BoundedPotential.add (hμ : BoundedPotential μ A) (hν : BoundedPotential ν B) :
    BoundedPotential (μ + ν) (A+B) := by
  refine ⟨fun x => ae_add_measure_iff.mpr ⟨hμ.diffuse x,hν.diffuse x⟩,
    fun x => (hμ.integrable x).add_measure (hν.integrable x),fun x => ?_⟩
  rw [potential,integral_add_measure (hμ.integrable x) (hν.integrable x)]
  exact add_le_add (hμ.bound x) (hν.bound x)

theorem BoundedPotential.integrable_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : BoundedPotential ν B) : Integrable kernel (μ.prod ν) := by
  have h (x y : Position) : kernel (x,y) = 1 / ‖y-x‖ := by
    rw [kernel,norm_sub_rev]
  refine (integrable_prod_iff (by unfold kernel; apply Measurable.aestronglyMeasurable; fun_prop)).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun x => by simp_rw [h]; exact hν.integrable x
  have hab (x y : Position) : ‖kernel (x,y)‖ = 1 / ‖y-x‖ := by
    rw [h,Real.norm_of_nonneg (by positivity)]
  simp_rw [hab]
  refine (integrable_const B).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (show AEStronglyMeasurable
      (Function.uncurry (fun x y : Position => 1 / ‖y-x‖)) (μ.prod ν) by
        unfold Function.uncurry; apply Measurable.aestronglyMeasurable; fun_prop).integral_prod_right'
  change ‖potential ν x‖ ≤ B
  rw [Real.norm_of_nonneg (potential_nonneg _ _)]
  exact hν.bound x

theorem BoundedPotential.finite [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : BoundedPotential μ A) (hν : BoundedPotential ν B) : SublinearCoulomb.finite μ ν := by
  have h := hμ.add hν
  refine ⟨?_,h.integrable_prod⟩
  refine (Measure.ae_prod_iff_ae_ae (p := fun p : Position × Position => p.1 ≠ p.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr ?_
  exact ae_of_all _ fun x => (h.diffuse x).mono fun _ hy => hy.symm

theorem cross_potential [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : BoundedPotential ν B) : cross μ ν = ∫ x, potential ν x ∂μ := by
  change (∫ p, kernel p ∂μ.prod ν) = _
  rw [integral_prod _ hν.integrable_prod]
  simp only [kernel,potential,norm_sub_rev]

theorem potential_integrable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : BoundedPotential ν B) : Integrable (potential ν) μ := by
  have h := (hν.integrable_prod (μ := μ)).integral_prod_left
  unfold potential
  simpa only [kernel,norm_sub_rev] using h

theorem cross_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν : BoundedPotential ν B) :
    cross μ ν ≤ μ.real Set.univ * B := by
  rw [cross_potential hν,← smul_eq_mul,← integral_const]
  exact integral_mono (potential_integrable hν) (integrable_const _) hν.bound

theorem radial_mass (μ : Measure Position) [IsFiniteMeasure μ] :
    (radialize μ).real Set.univ = μ.real Set.univ := by
  rw [measureReal_def,radialize,Measure.map_apply measurable_rotate MeasurableSet.univ]
  rw [Set.preimage_univ,← Set.univ_prod_univ,Measure.prod_prod,show law Set.univ = 1 from measure_univ,mul_one,measureReal_def]

theorem shell_integrable (h : μ ≪ volume) (hi : Integrable (fun y => 1/‖y‖) μ)
    (x : Position) : Integrable (fun y => 1 / max ‖x‖ ‖y‖) μ := by
  refine hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [h.ae_le (volume.ae_ne 0)] with y hy
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / max ‖x‖ ‖y‖)]
  exact one_div_le_one_div_of_le (norm_pos_iff.mpr hy) (le_max_right _ _)

theorem shell_average (x : Position) {y : Position} (hy : y ≠ 0) :
    ∫ g, 1 / ‖act g y - x‖ ∂law = 1 / max ‖x‖ ‖y‖ := by
  have hn := hpsSphere_newton 0 x (norm_pos_iff.mpr hy)
  rw [← orbit_law y,integral_map (continuous_orbit y).measurable.aemeasurable
    (by apply Measurable.aestronglyMeasurable; fun_prop),sub_zero,max_comm] at hn
  exact hn

theorem radial_potential_integrable (h : μ ≪ volume) (hi : Integrable (fun y => 1/‖y‖) μ)
    (x : Position) : Integrable (fun y => 1 / ‖y-x‖) (radialize μ) := by
  rw [radialize,integrable_map_measure (by apply Measurable.aestronglyMeasurable; fun_prop) measurable_rotate.aemeasurable]
  refine (integrable_prod_iff (by
    exact (show Measurable (fun p => 1 / ‖rotate p - x‖) from
      measurable_const.div (measurable_rotate.sub measurable_const).norm).aestronglyMeasurable)).mpr
      ⟨?_,?_⟩
  · filter_upwards [h.ae_le (volume.ae_ne 0)] with y hy
    apply nonzeroIntegrable
    change 0 < ∫ g, 1 / ‖act g y - x‖ ∂law
    rw [shell_average x hy]
    exact one_div_pos.mpr ((norm_pos_iff.mpr hy).trans_le (le_max_right _ _))
  refine (shell_integrable h hi x).congr ?_
  filter_upwards [h.ae_le (volume.ae_ne 0)] with y hy
  change 1 / max ‖x‖ ‖y‖ = ∫ g, ‖1 / ‖act g y - x‖‖ ∂law
  have hpos (g : G) : ‖1 / ‖act g y - x‖‖ = 1 / ‖act g y - x‖ :=
    Real.norm_of_nonneg (by positivity)
  simp_rw [hpos]
  exact (shell_average x hy).symm

theorem radial_newton [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1/‖y‖) μ) (x : Position) :
    potential (radialize μ) x = ∫ s, 1 / max ‖x‖ s ∂radii μ := by
  have hh := radial_potential_integrable h hi x
  rw [radialize,integrable_map_measure (by apply Measurable.aestronglyMeasurable; fun_prop) measurable_rotate.aemeasurable] at hh
  rw [potential,radialize,integral_map measurable_rotate.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop),
    radii,integral_map measurable_norm.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
  have he := integral_prod _ hh
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [h.ae_le (volume.ae_ne 0)] with y hy using shell_average x hy

theorem radial_bound [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1/‖y‖) μ) :
    BoundedPotential (radialize μ) (attraction μ) := by
  refine ⟨fun x => (radialize_ac h).ae_le (volume.ae_ne x),radial_potential_integrable h hi,fun x => ?_⟩
  rw [radial_newton h hi,radii,integral_map measurable_norm.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
  refine integral_mono_ae (shell_integrable h hi x) hi ?_
  filter_upwards [h.ae_le (volume.ae_ne 0)] with y hy
  exact one_div_le_one_div_of_le (norm_pos_iff.mpr hy) (le_max_right _ _)

theorem radial_energy [IsFiniteMeasure μ] (h : μ ≪ volume)
    (hi : Integrable (fun y => 1/‖y‖) μ) :
    Integrable kernel ((radialize μ).prod (radialize μ)) ∧
    cross (radialize μ) (radialize μ) / 2 ≤ μ.real Set.univ * attraction μ / 2 := by
  have hb := radial_bound h hi
  refine ⟨hb.integrable_prod,div_le_div_of_nonneg_right ?_ (by norm_num)⟩
  exact (cross_le hb).trans_eq (by rw [radial_mass])

end
end AtomicIonization.Unconditional.Screening
