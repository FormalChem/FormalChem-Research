module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPSSphere

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
namespace AtomicIonization.Unconditional.Rotation
noncomputable section
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev G := unitary (V →L[ℝ] V)
scoped instance : ContinuousStar (V →L[ℝ] V) :=
  ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := V)).continuous⟩
scoped instance : CompactSpace G := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : V →L[ℝ] V) 1).of_isClosed_subset isClosed_unitary ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  apply u.opNorm_le_bound (by norm_num)
  intro x
  rw [one_mul]
  exact (Unitary.norm_map (⟨u,hu⟩ : G) x).le

scoped instance : MeasurableSpace G := borel G
scoped instance : BorelSpace G := ⟨rfl⟩
def law : Measure G :=
  Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts G)
instance : IsProbabilityMeasure law := ⟨Measure.haarMeasure_self⟩
instance : Measure.IsHaarMeasure law := by unfold law; infer_instance
def act (g : G) : C(V,V) := ⟨g.val, g.val.continuous⟩
theorem mp (g : G) : MeasurePreserving (act g) volume volume :=
  (Unitary.linearIsometryEquiv g).measurePreserving
theorem cont : Continuous act := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd
theorem strong (f : Lp ℝ 2 (volume : Measure V)) :
    Continuous (fun g : G => Lp.compMeasurePreserving (act g) (mp g) f) :=
  continuous_const.compMeasurePreservingLp cont mp (by norm_num)

open Universal
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 900000

theorem norm_act (g : G) (x : V) : ‖act g x‖ = ‖x‖ := Unitary.norm_map g x

theorem continuous_action : Continuous (fun p : G × V => act p.1 p.2) :=
  (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

theorem continuous_orbit (x : V) : Continuous (fun g : G => act g x) :=
  continuous_action.comp (continuous_id.prodMk continuous_const)

instance : Measure.IsMulRightInvariant law := by
  constructor
  intro u
  have : IsProbabilityMeasure (law.map (· * u)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const u).aemeasurable).mpr inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem orbit_congr {x y : V} (h : ‖x‖ = ‖y‖) :
    law.map (fun g => act g x) = law.map (fun g => act g y) := by
  let U := (ℝ ∙ (x-y))ᗮ.reflection
  let u : G := Unitary.linearIsometryEquiv.symm U
  have hu : act u x = y := Submodule.reflection_sub h
  have he : (fun g => act g y) = (fun g => act g x) ∘ (fun g : G => g * u) := by
    funext g
    rw [← hu]
    rfl
  rw [he, ← Measure.map_map (continuous_orbit x).measurable (measurable_mul_const u),
    (measurePreserving_mul_right law u).map_eq]

theorem sphere_invariant (g : G) (r : ℝ) :
    (hpsSphere 0 r).map (act g) = hpsSphere 0 r := by
  let U := Unitary.linearIsometryEquiv g
  have he : act g ∘ (fun x : V => (0:V) + r • x) = (fun x => (0:V) + r • x) ∘ U := by
    funext x
    change U (0 + r • x) = 0 + r • U x
    simp
  unfold hpsSphere
  rw [Measure.map_map (act g).continuous.measurable (by fun_prop), he,
    ← Measure.map_map (by fun_prop) U.continuous.measurable, sphereLaw_isometry]

/-- Averaging an orbit on O(3) gives the previously constructed spherical law. -/
theorem orbit_law (x : V) : law.map (fun g => act g x) = hpsSphere 0 ‖x‖ := by
  let σ := hpsSphere 0 ‖x‖
  have hs : ∀ᵐ y ∂σ, ‖y‖ = ‖x‖ := by
    unfold σ
    rw [hpsSphere, ae_map_iff (by fun_prop)
      (measurableSet_eq_fun measurable_norm measurable_const)]
    filter_upwards [sphereLaw_unit] with y hy
    simp [norm_smul,hy]
  ext S hS
  let f := S.indicator (1 : V → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator hS
  have h1 (y : V) : ∫⁻ g, f (act g y) ∂law = (law.map (fun g => act g y)) S := by
    unfold f
    rw [← lintegral_indicator_one hS, lintegral_map hf (continuous_orbit y).measurable]
  have h2 (g : G) : ∫⁻ y, f (act g y) ∂σ = σ S := by
    unfold σ f
    rw [← lintegral_map hf (act g).continuous.measurable, sphere_invariant,lintegral_indicator_one hS]
  calc
    _ = ∫⁻ _ : V, (law.map (fun g => act g x)) S ∂σ := by simp
    _ = ∫⁻ y, ∫⁻ g, f (act g y) ∂law ∂σ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hs] with y hy
      rw [h1, orbit_congr hy]
    _ = ∫⁻ g, ∫⁻ y, f (act g y) ∂σ ∂law :=
      lintegral_lintegral_swap (hf.comp (continuous_action.comp continuous_swap).measurable).aemeasurable
    _ = σ S := by simp [h2]

end
end AtomicIonization.Unconditional.Rotation
