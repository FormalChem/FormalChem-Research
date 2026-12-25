module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearRadialNewton

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening
open Universal MeasureTheory SublinearCoulomb
noncomputable section
set_option maxHeartbeats 1200000

def radialV (Z : ℝ) (μ : Measure Position) : ℝ :=
  cross (radialize μ) (radialize μ) / 2 - Z * attraction μ

def layer (r t : ℝ) := (if r ≤ t then (1:ℝ) else 0) / t^2

theorem reciprocal_layer {r : ℝ} (hr : 0 < r) :
    (∫ t in Set.Ioi (0:ℝ), (if r ≤ t then (1:ℝ) else 0) / t^2) = 1/r := by
  have he : layer r = (Set.Ici r).indicator (fun t => 1/t^2) := by
    funext t
    simp [layer,Set.indicator,ite_div]
  change (∫ t in Set.Ioi (0:ℝ), layer r t) = _
  rw [he,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Set.Ici_subset_Ioi.mpr hr),
    integral_Ici_eq_integral_Ioi]
  have h := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hr
  rw [show (-2:ℝ) + 1 = -1 by norm_num,Real.rpow_neg_one] at h
  have he' : (fun t : ℝ => 1/t^2) = fun t => t ^ (-2:ℝ) := by
    funext t
    rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast]
    norm_num [one_div]
  rw [he',h]
  simp [one_div]

private theorem layers {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (r : X → ℝ) (hm : Measurable r) (hp : ∀ᵐ x ∂μ, 0 < r x)
    (hi : Integrable (fun x => 1/r x) μ) (m : ℝ → ℝ)
    (he : ∀ t, (∫ x, if r x ≤ t then (1:ℝ) else 0 ∂μ) = m t) :
    IntegrableOn (fun t => m t / t^2) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0:ℝ), m t / t^2) = ∫ x, 1/r x ∂μ := by
  let f := fun x t => layer (r x) t
  have h : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Set.Ioi 0))) := by
    refine (integrable_prod_iff ?_).mpr ⟨?_,?_⟩
    · unfold Function.uncurry f layer
      exact ((Measurable.ite (measurableSet_le (hm.comp measurable_fst) measurable_snd)
        measurable_const measurable_const).div (measurable_snd.pow_const _)).aestronglyMeasurable
    · filter_upwards [hp] with x hx
      exact nonzeroIntegrable ((one_div_pos.mpr hx).trans_eq (reciprocal_layer hx).symm)
    refine hi.congr ?_
    filter_upwards [hp] with x hx
    have hpos (t : ℝ) : 0 ≤ f x t := by unfold f layer; split <;> positivity
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hpos _)]
    exact (reciprocal_layer hx).symm
  have eq : (fun t => m t / t^2) = fun t => ∫ x, f x t ∂μ := by
    funext t
    rw [← he t,← integral_div]
    rfl
  rw [eq]
  refine ⟨h.integral_prod_right,?_⟩
  rw [← integral_integral_swap h]
  exact integral_congr_ae (hp.mono fun _ hx => reciprocal_layer hx)

variable {μ ν : Measure Position} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem attraction_layers (h : μ ≪ volume) (hi : Integrable (fun x => 1/‖x‖) μ) :
    IntegrableOn (fun t => cumulative μ t / t^2) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0:ℝ), cumulative μ t / t^2) = attraction μ :=
  layers (fun x : Position => ‖x‖) measurable_norm
    (by filter_upwards [h.ae_le (volume.ae_ne (0:Position))] with _ hx using norm_pos_iff.mpr hx)
    hi _ (fun t => (cumulative_indicator μ t).symm)

theorem direct_layers (h : μ ≪ volume) (hi : Integrable (fun x => 1/‖x‖) μ) :
    IntegrableOn (fun t => (cumulative μ t)^2 / t^2) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0:ℝ), (cumulative μ t)^2 / t^2) = cross (radialize μ) (radialize μ) := by
  let r := fun p : Position × Position => max ‖p.1‖ ‖p.2‖
  have hp : ∀ᵐ p ∂μ.prod μ, 0 < r p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (h.ae_le (volume.ae_ne (0:Position)))]
      with p hp using (norm_pos_iff.mpr hp).trans_le (le_max_right _ _)
  have hj : Integrable (fun p => 1/r p) (μ.prod μ) := by
    refine (integrable_prod_iff (by unfold r; apply Measurable.aestronglyMeasurable; fun_prop)).mpr
      ⟨ae_of_all _ (shell_integrable h hi),?_⟩
    have hdom (x : Position) : (∫ y, ‖1/r (x,y)‖ ∂μ) = potential (radialize μ) x := by
      rw [radial_newton h hi,radii,integral_map measurable_norm.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ => Real.norm_of_nonneg (by unfold r; positivity))
    simp_rw [hdom]
    exact potential_integrable (radial_bound h hi)
  have he (t : ℝ) : (∫ p, if r p ≤ t then (1:ℝ) else 0 ∂μ.prod μ) = (cumulative μ t)^2 := by
    rw [cumulative_indicator,sq,← integral_prod_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by simp [r,ite_and]; split_ifs <;> rfl
  obtain ⟨hi',he'⟩ := layers r (by unfold r; fun_prop) hp hj _ he
  refine ⟨hi',he'.trans ?_⟩
  rw [integral_prod _ hj,cross_potential (radial_bound h hi)]
  have eq (x : Position) : (∫ y, 1/r (x,y) ∂μ) = potential (radialize μ) x := by
    rw [radial_newton h hi,radii,integral_map measurable_norm.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
  simp_rw [eq]
  let g := fun a => ∫ s, 1 / max a s ∂radii μ
  have hg : Measurable g := by
    exact (show Measurable (fun p : ℝ × ℝ => 1 / max p.1 p.2) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable
  have ht (ρ : Measure Position) : (∫ x, potential (radialize μ) x ∂ρ) = ∫ a, g a ∂radii ρ := by
    rw [radii,integral_map measurable_norm.aemeasurable hg.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ (radial_newton h hi))
  rw [ht,ht (radialize μ),radii_radialize]

def chargeLayer (Z : ℝ) (μ : Measure Position) (t : ℝ) :=
  (cumulative μ t)^2 / t^2 - 2 * Z * (cumulative μ t / t^2)

theorem potential_layers (Z : ℝ) (h : μ ≪ volume) (hi : Integrable (fun x => 1/‖x‖) μ) :
    IntegrableOn (chargeLayer Z μ) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0:ℝ), chargeLayer Z μ t) = 2 * radialV Z μ := by
  obtain ⟨a,ha⟩ := attraction_layers h hi
  obtain ⟨b,hb⟩ := direct_layers h hi
  refine ⟨b.sub (a.const_mul (2*Z)),?_⟩
  unfold chargeLayer radialV
  rw [integral_sub b (a.const_mul (2*Z)),integral_const_mul,ha,hb]
  ring

def layerDifference (Z : ℝ) (μ ν : Measure Position) (t : ℝ) :=
  ((Z - cumulative μ t)^2 - (Z - cumulative ν t)^2) / t^2

theorem layer_cake_difference (Z : ℝ)
    (h : μ ≪ volume) (hi : Integrable (fun x => 1/‖x‖) μ)
    (k : ν ≪ volume) (ki : Integrable (fun x => 1/‖x‖) ν) :
    IntegrableOn (layerDifference Z μ ν) (Set.Ioi 0) ∧
      radialV Z μ - radialV Z ν = (∫ t in Set.Ioi (0:ℝ), layerDifference Z μ ν t) / 2 := by
  obtain ⟨a,ha⟩ := potential_layers Z h hi
  obtain ⟨b,hb⟩ := potential_layers Z k ki
  have eq : layerDifference Z μ ν = fun t => chargeLayer Z μ t - chargeLayer Z ν t := by
    funext t
    unfold layerDifference chargeLayer
    ring
  rw [eq]
  refine ⟨a.sub b,?_⟩
  rw [integral_sub a b,ha,hb]
  ring


open Filter
open scoped Topology

theorem truncated_layer_cake (Z : ℝ)
    (h : μ ≪ volume) (hi : Integrable (fun x => 1/‖x‖) μ)
    (k : ν ≪ volume) (ki : Integrable (fun x => 1/‖x‖) ν) :
    Tendsto (fun ε => (∫ t in Set.Ioi ε, layerDifference Z μ ν t) / 2)
      (𝓝[>] (0:ℝ)) (𝓝 (radialV Z μ - radialV Z ν)) := by
  obtain ⟨hint,he⟩ := layer_cake_difference Z h hi k ki
  rw [he]
  exact ((hint.continuousWithinAt_Ici_primitive_Ioi.mono Set.Ioi_subset_Ici_self).tendsto).div_const _

end
end AtomicIonization.Unconditional.Screening
