module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearRotationHaar
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearDyadic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening
open MeasureTheory Filter OAI.CoulombAtom Universal Rotation
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1100000

variable {N : ℕ}
attribute [local irreducible] fermionGraph graphFormVector graphComponent

def spinMeasure (F : fermionGraph N) (s : Spins N) : Measure (Configuration N) :=
  volume.withDensity fun x => ENNReal.ofReal (‖graphComponent s none F x‖^2)

theorem spin_integrable (F : fermionGraph N) (s : Spins N) (f : Configuration N → ℝ) :
    Integrable f (spinMeasure F s) ↔
      Integrable (fun x => f x * ‖graphComponent s none F x‖^2) := by
  have h := (Lp.memLp (graphComponent s none F)).norm.integrable_sq
  rw [spinMeasure, integrable_withDensity_iff_integrable_smul₀'
    h.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

instance (F : fermionGraph N) (s : Spins N) : IsFiniteMeasure (spinMeasure F s) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  rw [spin_integrable]
  simpa only [one_mul] using (Lp.memLp (graphComponent s none F)).norm.integrable_sq

theorem spin_integral (F : fermionGraph N) (s : Spins N) (f : Configuration N → ℝ) :
    ∫ x, f x ∂spinMeasure F s = ∫ x, f x * ‖graphComponent s none F x‖^2 := by
  have h := (Lp.memLp (graphComponent s none F)).norm.integrable_sq
  rw [spinMeasure,integral_withDensity_eq_integral_toReal_smul₀ h.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

/-- Expected counting measure of the particles, summed over spin sectors. -/
def marginal (F : fermionGraph N) : Measure Position :=
  ∑ s : Spins N, ∑ i : Fin N, (spinMeasure F s).map (fun x => x i)

instance (F : fermionGraph N) : IsFiniteMeasure (marginal F) := by
  unfold marginal
  infer_instance

theorem marginal_ac (F : fermionGraph N) : marginal F ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  have h (s : Spins N) (i : Fin N) : (spinMeasure F s).map (fun x => x i) S = 0 :=
    ((withDensity_absolutelyContinuous _ _).map (measurable_pi_apply i)).trans
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (volume : Measure Space)) i).absolutelyContinuous h0
  simp [marginal, h]

theorem marginal_integral (F : fermionGraph N) {f : Position → ℝ} (hf : Measurable f)
    (hi : ∀ s i, Integrable (fun x : Configuration N =>
      f (x i) * ‖graphComponent s none F x‖^2)) :
    Integrable f (marginal F) ∧
      ∫ x, f x ∂marginal F = weightedMass F (fun x => ∑ i, f (x i)) := by
  have hi' (s : Spins N) (i : Fin N) :
      Integrable f ((spinMeasure F s).map (fun x => x i)) :=
    (integrable_map_measure hf.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mpr
      ((spin_integrable _ _ _).mpr (hi s i))
  have h (s : Spins N) : Integrable f (∑ i : Fin N, (spinMeasure F s).map (fun x => x i)) :=
    integrable_finsetSum_measure.mpr fun i _ => hi' s i
  refine ⟨integrable_finsetSum_measure.mpr fun s _ => h s,?_⟩
  rw [marginal,integral_finsetSum_measure (fun s _ => h s),weightedMass]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.sum_mul]
  rw [integral_finsetSum_measure (fun i _ => hi' s i),integral_finsetSum _ (fun i _ => hi s i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,spin_integral]

def attraction (μ : Measure Position) := ∫ x, 1 / ‖x‖ ∂μ

theorem marginal_attraction (F : fermionGraph N) :
    Integrable (fun x => 1 / ‖x‖) (marginal F) ∧
      attraction (marginal F) = formNuclear (graphFormVector F) := by
  have hi (s : Spins N) (i : Fin N) :
      Integrable (fun x : Configuration N => 1 / ‖x i‖ * ‖graphComponent s none F x‖^2) := by
    simpa only [graphFormVector_value_eq,div_eq_mul_inv,one_mul,mul_comm] using
      nuclear_integrable i ((graphFormVector_sobolev F).1 s) ((graphFormVector_sobolev F).2.1 s i)
        ((graphFormVector_sobolev F).2.2.1 s i)
  obtain ⟨hh,he⟩ := marginal_integral F (f := fun x => 1 / ‖x‖) (by fun_prop) hi
  refine ⟨hh,he.trans ?_⟩
  unfold weightedMass formNuclear
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.sum_mul,graphFormVector_value_eq]
  rw [integral_finsetSum _ (fun i _ => hi s i)]
  simp only [div_eq_mul_inv,one_mul,mul_comm]

theorem marginal_mass (F : fermionGraph N) :
    (marginal F).real Set.univ = N * formMass (graphFormVector F) := by
  have h := (marginal_integral F (f := fun _ => 1) measurable_const (fun s i => by
    simpa only [one_mul] using (Lp.memLp (graphComponent s none F)).norm.integrable_sq)).2
  simpa [weightedMass,formMass,graphFormVector_value_eq,integral_const_mul,Finset.mul_sum] using h

def rotate (p : Position × G) : Position := act p.2 p.1

theorem measurable_rotate : Measurable rotate :=
  (continuous_action.comp continuous_swap).measurable

def radialize (μ : Measure Position) := (μ.prod law).map rotate

instance (μ : Measure Position) [IsFiniteMeasure μ] : IsFiniteMeasure (radialize μ) := by
  unfold radialize
  infer_instance

def radii (μ : Measure Position) := μ.map (fun x => ‖x‖)

instance (μ : Measure Position) [IsFiniteMeasure μ] : IsFiniteMeasure (radii μ) := by
  unfold radii
  infer_instance

theorem radii_radialize (μ : Measure Position) : radii (radialize μ) = radii μ := by
  have he : (fun x : Position => ‖x‖) ∘ rotate =
      (fun x : Position => ‖x‖) ∘ (Prod.fst : Position × G → Position) := by
    funext p
    exact norm_act _ _
  rw [radii,radialize,Measure.map_map measurable_norm measurable_rotate,he,
    ← Measure.map_map measurable_norm measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  rfl

theorem radialize_ac {μ : Measure Position} [IsFiniteMeasure μ] (h : μ ≪ volume) :
    radialize μ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [radialize,Measure.map_apply measurable_rotate hS,← Measure.prod_swap (μ := law) (ν := μ),
    Measure.map_apply measurable_swap (measurable_rotate hS),
    Measure.prod_apply (measurable_swap (measurable_rotate hS))]
  have he (g : G) : μ (act g ⁻¹' S) = 0 := h (by rw [(mp g).measure_preimage hS.nullMeasurableSet,h0])
  change (∫⁻ g, μ (act g ⁻¹' S) ∂law) = 0
  simp [he]

/-- Lebesgue densities, with the spin sum and total particle count included. -/
def density (μ : Measure Position) (x : Position) : ℝ := (μ.rnDeriv volume x).toReal
def oneBody (F : fermionGraph N) := density (marginal F)
def n (F : fermionGraph N) := density (radialize (marginal F))

theorem integral_density {μ : Measure Position} [IsFiniteMeasure μ] (h : μ ≪ volume)
    (f : Position → ℝ) : (∫ x, density μ x * f x) = ∫ x, f x ∂μ := by
  have he := integral_withDensity_eq_integral_toReal_smul (μ.measurable_rnDeriv volume)
    (μ.rnDeriv_lt_top volume) f
  rw [Measure.withDensity_rnDeriv_eq _ _ h] at he
  exact he.symm

theorem radii_pos {μ : Measure Position} (h : μ ≪ volume) : ∀ᵐ r ∂radii μ, 0 < r := by
  rw [radii,ae_map_iff measurable_norm.aemeasurable measurableSet_Ioi]
  filter_upwards [h.ae_le (volume.ae_ne (0:Position))] with x hx using norm_pos_iff.mpr hx

theorem radii_noAtoms {μ : Measure Position} (h : μ ≪ volume) : NullSingletonClass (radii μ) := by
  constructor
  intro r
  rw [radii,Measure.map_apply measurable_norm (measurableSet_singleton _)]
  apply h
  rw [← volume.addHaar_sphere (0:Position) r]
  congr 1
  ext x
  simp

def cumulative (μ : Measure Position) (t : ℝ) :=
  ∫ _ in Set.Iic t, (1:ℝ) ∂radii μ

theorem cumulative_continuous {μ : Measure Position} [IsFiniteMeasure μ] (h : μ ≪ volume) :
    Continuous (cumulative μ) := by
  have := radii_noAtoms h
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((integrable_const (μ := radii μ) (1:ℝ)).integrableOn
    (s := Set.Iic (t+1))).continuousOn_Iic_primitive_Iic.continuousAt
      (Iic_mem_nhds (by linarith : t < t+1))

theorem cumulative_indicator (μ : Measure Position) (t : ℝ) :
    cumulative μ t = ∫ x, (if ‖x‖ ≤ t then (1:ℝ) else 0) ∂μ := by
  rw [cumulative,← integral_indicator measurableSet_Iic,radii,
    integral_map measurable_norm.aemeasurable (aestronglyMeasurable_const.indicator measurableSet_Iic)]
  rfl

theorem cumulative_zero {μ : Measure Position} (h : μ ≪ volume) : cumulative μ 0 = 0 := by
  rw [cumulative_indicator]
  apply integral_eq_zero_of_ae
  filter_upwards [h.ae_le (volume.ae_ne (0:Position))] with x hx
  exact ite_eq_right (norm_pos_iff.mpr hx).not_ge

theorem attraction_radialize (μ : Measure Position) :
    attraction (radialize μ) = attraction μ := by
  have he (ν : Measure Position) : attraction ν = ∫ r, 1/r ∂radii ν :=
    (integral_map measurable_norm.aemeasurable
      (show AEStronglyMeasurable (fun r : ℝ => 1/r) (radii ν) by fun_prop)).symm
  rw [he, radii_radialize,← he]

theorem n_nuclear (F : fermionGraph N) :
    (∫ x, n F x / ‖x‖) = formNuclear (graphFormVector F) := by
  simpa only [n,div_eq_mul_inv,one_mul] using
    (integral_density (radialize_ac (marginal_ac F)) (fun x => 1/‖x‖)).trans
      ((attraction_radialize _).trans (marginal_attraction F).2)

private theorem measurable_ball (t : ℝ) : Measurable (fun x : Position => if ‖x‖ ≤ t then (1:ℝ) else 0) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const

theorem massAt_eq (F : fermionGraph N) (t : ℝ) :
    massAt F t = cumulative (marginal F) t := by
  rw [cumulative_indicator]
  symm
  refine (marginal_integral F (f := fun x => if ‖x‖ ≤ t then 1 else 0)
    (measurable_ball t) ?_).2
  intro s i
  refine ((Lp.memLp (graphComponent s none F)).norm.integrable_sq).bdd_mul (c := 1)
    ((measurable_ball t).comp (measurable_pi_apply i)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => (show ‖if ‖x i‖ ≤ t then (1:ℝ) else 0‖ ≤ 1 by split <;> simp)

theorem massAt_n (F : fermionGraph N) (t : ℝ) :
    massAt F t = ∫ x in Metric.closedBall (0:Position) t, n F x := by
  rw [massAt_eq,cumulative,← radii_radialize (marginal F)]
  change cumulative (radialize (marginal F)) t = _
  rw [cumulative_indicator,← integral_density (radialize_ac (marginal_ac F)),
    ← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [n,Set.indicator,Metric.mem_closedBall]

theorem massAt_continuous (F : fermionGraph N) : Continuous (massAt F) := by
  simp_rw [funext (massAt_eq F)]
  exact cumulative_continuous (marginal_ac F)

theorem massAt_le (F : fermionGraph N) {t : ℝ} (ht : 0 < t) :
    massAt F t ≤ formNuclear (graphFormVector F) * t := by
  obtain ⟨hi,he⟩ := marginal_attraction F
  rw [massAt_eq,cumulative_indicator,← he,attraction,← integral_mul_const]
  refine integral_mono_ae ?_ (hi.mul_const _) ?_
  · refine (integrable_const (μ := marginal F) (1:ℝ)).mono' (measurable_ball t).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by split <;> simp
  filter_upwards [(marginal_ac F).ae_le (volume.ae_ne (0:Position))] with x hx
  split
  next hx' =>
    rw [one_div,inv_mul_eq_div]
    exact (one_le_div (norm_pos_iff.mpr hx)).mpr hx'
  exact mul_nonneg (by positivity) ht.le

theorem crossing_lower {Z a : ℝ} (F : fermionGraph N) (hZ : 0 < Z) (ha : 0 < a)
    (hm : massAt F a = Z) (hA : formNuclear (graphFormVector F) ≤ 4 * Z^((4:ℝ)/3)) :
    Z^(-(1:ℝ)/3)/4 ≤ a := by
  have he := (massAt_le F ha).trans (mul_le_mul_of_nonneg_right hA ha.le)
  rw [hm,show (4:ℝ)/3 = 1/3+1 by norm_num,Real.rpow_add_one hZ.ne'] at he
  rw [neg_div, Real.rpow_neg hZ.le]
  have hp := Real.rpow_pos_of_pos hZ ((1:ℝ)/3)
  field_simp
  apply le_of_mul_le_mul_left _ hZ
  linarith only [he]


theorem massAt_zero (F : fermionGraph N) : massAt F 0 = 0 :=
  (massAt_eq F _).trans (cumulative_zero (marginal_ac F))

theorem massAt_nonneg (F : fermionGraph N) (t : ℝ) : 0 ≤ massAt F t := by
  rw [massAt_eq,cumulative]
  exact integral_nonneg fun _ => zero_le_one

theorem density_nonneg (μ : Measure Position) (x : Position) : 0 ≤ density μ x :=
  ENNReal.toReal_nonneg

theorem density_measurable (μ : Measure Position) : Measurable (density μ) :=
  (μ.measurable_rnDeriv volume).ennreal_toReal

theorem density_integrable {μ : Measure Position} [IsFiniteMeasure μ] (h : μ ≪ volume)
    {f : Position → ℝ} (hi : Integrable f μ) :
    Integrable (fun x => density μ x * f x) := by
  have he := integrable_withDensity_iff_integrable_smul' (μ.measurable_rnDeriv volume)
    (μ.rnDeriv_lt_top volume) (g := f)
  rw [Measure.withDensity_rnDeriv_eq _ _ h] at he
  exact he.mp hi

theorem n_integrable (F : fermionGraph N) : Integrable (n F) := by
  simpa only [n,mul_one] using
    density_integrable (radialize_ac (marginal_ac F)) (integrable_const (1:ℝ))

theorem n_nuclear_bound {Z : ℝ} (F : fermionGraph N)
    (hA : formNuclear (graphFormVector F) ≤ 4 * Z^((4:ℝ)/3)) :
    (∫ x, n F x / ‖x‖) ≤ 4 * Z^((4:ℝ)/3) :=
  (n_nuclear F).trans_le hA

end
end AtomicIonization.Unconditional.Screening
