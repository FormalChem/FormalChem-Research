module

public import FormalChemResearch.PerdewSunFx.Sharp.Riesz
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

namespace FormalChemResearch.PerdewSunFx.Sharp

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory Filter Set
open scoped Topology

noncomputable section
set_option maxHeartbeats 900000

private abbrev UnitSphere := Metric.sphere (0 : Space) 1

private def sphereIntegral (g : Space → ℝ) (r : ℝ) : ℝ :=
  ∫ u : UnitSphere, g (r • (u : Space)) ∂(volume : Measure Space).toSphere

private theorem radial_integral_three (f : ℝ → ℝ) :
    (∫ x : Space, f ‖x‖) = 4 * Real.pi * ∫ t in Ioi (0 : ℝ), t^2 * f t := by
  simpa only [mul_comm (f _) (_ ^ 2)] using integral_radial f

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Cylinder := WithLp 2 (ℝ × Plane)

private theorem ball_slice_integral (R : ℝ) (hR : 0 < R) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x in Metric.ball (0:Cylinder) R, g x.fst =
      ∫ z in -R..R, Real.pi * (R^2-z^2) * g z := by
  classical
  let U := Metric.ball (0:Cylinder) R
  have hu : MeasurableSet U := Metric.isOpen_ball.measurableSet
  let I (p : ℝ × Plane) := U.indicator (fun x : Cylinder => g x.fst) (WithLp.toLp 2 p)
  have hci : Continuous (fun x : Cylinder => g x.fst) := hg.comp (by fun_prop)
  have hi : Integrable I := (WithLp.volume_preserving_toLp ℝ Plane).integrable_comp_of_integrable
    ((hci.continuousOn.integrableOn_compact (isCompact_closedBall (0:Cylinder) R)).mono_set
      Metric.ball_subset_closedBall |>.integrable_indicator hu)
  have hsec (z : ℝ) (y : Plane) : I (z,y) =
      (Metric.ball (0:Plane) (Real.sqrt (R^2-z^2))).indicator (fun _ => g z) y := by
    have e : WithLp.toLp 2 (z,y) ∈ U ↔ y ∈ Metric.ball (0:Plane) (Real.sqrt (R^2-z^2)) := by
      simp only [U, Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
      have hp := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (z,y))
      change ‖WithLp.toLp 2 (z,y)‖^2 = ‖z‖^2 + ‖y‖^2 at hp
      rw [Real.norm_eq_abs, sq_abs] at hp
      rw [← sq_lt_sq₀ (norm_nonneg _) hR.le, hp]
      constructor <;> intro h <;> linarith
    by_cases hy : y ∈ Metric.ball (0:Plane) (Real.sqrt (R^2-z^2))
    · simp [I, e.mpr hy, hy]
    · simp [I, mt e.mp hy, hy]
  rw [← integral_indicator hu]
  rw [← (WithLp.volume_preserving_toLp ℝ Plane).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × Plane)).measurableEmbedding]
  change (∫ p, I p) = _
  rw [show (∫ p, I p) = ∫ z, ∫ y, I (z,y) from integral_prod I hi]
  simp_rw [hsec, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : z ∈ Set.Ioc (-R) R
  · obtain ⟨hz₁,hz₂⟩ := hz
    have hn : 0 ≤ R^2-z^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ R+z) (sub_nonneg.mpr hz₂)]
    simp [Set.indicator_of_mem (show z ∈ Set.Ioc (-R) R from ⟨hz₁,hz₂⟩), Measure.real,
      EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal, Real.sqrt_nonneg, Real.pi_pos.le,
      Real.sq_sqrt hn, mul_comm (R^2-z^2)]
  · have hn : R^2-z^2 ≤ 0 := by
      by_cases he : z ≤ -R
      · nlinarith [mul_nonneg (show 0 ≤ -z-R by linarith) (show 0 ≤ -z+R by linarith)]
      · have hrz : R < z := lt_of_not_ge fun h => hz ⟨lt_of_not_ge he,h⟩
        nlinarith [mul_nonneg (show 0 ≤ z-R by linarith) (show 0 ≤ z+R by linarith)]
    simp [Set.indicator_of_notMem hz, Real.sqrt_eq_zero_of_nonpos hn]

private def alignAxis : Space → Space ≃ₗᵢ[ℝ] Cylinder := fun v => by
  have dimC : Module.finrank ℝ Cylinder = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]
    simp [Plane]
  let e : Space ≃ₗᵢ[ℝ] Cylinder := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr dimC.symm)).trans
    (stdOrthonormalBasis ℝ Cylinder).repr.symm
  let b : Cylinder := WithLp.toLp 2 (‖v‖, (0:Plane))
  exact e.trans (Submodule.reflection (ℝ ∙ (e v-b))ᗮ)

private theorem alignAxis_apply (v : Space) :
    alignAxis v v = WithLp.toLp 2 (‖v‖, (0:Plane)) := by
  unfold alignAxis
  rw [LinearIsometryEquiv.trans_apply]
  apply Submodule.reflection_sub
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
  simp

private theorem ball_projection (v : Space) (R : ℝ) (hR : 0 < R) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x in Metric.ball (0:Space) R, g (inner ℝ x v) =
      ∫ z in -R..R, Real.pi * (R^2-z^2) * g (z*‖v‖) := by
  let e := alignAxis v
  have he (x : Space) : inner ℝ x v = (e x).fst * ‖v‖ := by
    rw [← e.inner_map_map x v, show e v = _ from alignAxis_apply v]
    simp [WithLp.prod_inner_apply, mul_comm]
  simp_rw [he]
  have hU : e ⁻¹' Metric.ball (0:Cylinder) R = Metric.ball 0 R := by
    ext x
    simp [Metric.mem_ball]
  have h := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun p : Cylinder => g (p.fst*‖v‖)) (Metric.ball 0 R)
  rw [hU] at h
  exact h.trans (ball_slice_integral R hR _ (hg.comp (continuous_id.mul_const _)))

private theorem interval_primitive (g : ℝ → ℝ) (hg : Continuous g) (R : ℝ) :
    HasDerivAt (fun r => ∫ z in -r..r, g z) (g R + g (-R)) R := by
  let P (s : ℝ) := ∫ z in (0:ℝ)..s, g z
  have hP (s : ℝ) : HasDerivAt P (g s) s := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable ..) hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have he (s : ℝ) : (∫ z in -s..s, g z) = P s - P (-s) := by
    dsimp [P]
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ:=volume) 0 (-s))
      (hg.intervalIntegrable (μ:=volume) (-s) s)]
  simp_rw [he]
  convert! (hP R).sub ((hP (-R)).comp R (hasDerivAt_id R).neg) using 1
  simp

private theorem ball_projection_deriv (v : Space) (R : ℝ) (hR : 0 < R) (g : ℝ → ℝ) (hg : Continuous g) :
    HasDerivAt (fun r => ∫ x in Metric.ball (0:Space) r, g (inner ℝ x v))
      (2*Real.pi*R*(∫ z in -R..R, g (z*‖v‖))) R := by
  let G (z : ℝ) := g (z*‖v‖)
  have hG : Continuous G := hg.comp (continuous_id.mul_const _)
  let H (z : ℝ) := z^2*G z
  have hH : Continuous H := (continuous_id.pow 2).mul hG
  have hp (r : ℝ) (hr : 0 < r) : (∫ x in Metric.ball (0:Space) r, g (inner ℝ x v)) =
      Real.pi * (r^2*(∫ z in -r..r, G z) - ∫ z in -r..r, H z) := by
    rw [ball_projection v r hr g hg]
    have h (z : ℝ) : Real.pi * (r^2-z^2) * g (z*‖v‖) = Real.pi*(r^2*G z - H z) := by dsimp [G,H]; ring
    simp_rw [h, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · exact (continuous_const.mul hG).intervalIntegrable ..
    · exact hH.intervalIntegrable ..
  apply HasDerivAt.congr_of_eventuallyEq _ (Filter.eventually_of_mem (Ioi_mem_nhds hR) hp)
  convert! (((hasDerivAt_id R).pow 2).mul (interval_primitive G hG R) |>.sub
    (interval_primitive H hH R)).const_mul Real.pi using 1
  (change _ = Real.pi * ((2 * R ^ (2-1) * 1 * _) + R^2 * (G R + G (-R)) - (H R + H (-R))); dsimp [H,G]; ring)


private theorem continuous_sphereIntegral (g : Space → ℝ) (hg : Continuous g) :
    Continuous (sphereIntegral g) := by
  have h : Continuous (Function.uncurry (fun (r:ℝ) (u:UnitSphere) => g (r • (u:Space)))) := by
    fun_prop
  change Continuous (fun r : ℝ => ∫ u : UnitSphere, g (r • (u:Space)) ∂(volume : Measure Space).toSphere)
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Space).toSphere) h (s := Set.univ) isCompact_univ

private theorem ball_polar (g : Space → ℝ) (R : ℝ) (hR : 0 < R)
    (hi : IntegrableOn g (Metric.ball (0:Space) R)) :
    ∫ x in Metric.ball (0:Space) R, g x = ∫ t in (0:ℝ)..R, t^2*sphereIntegral g t := by
  classical
  let σ := (volume : Measure Space).toSphere
  let τ := Measure.volumeIoiPow 2
  let A := ({(0:Space)}ᶜ : Set Space)
  let U := Metric.ball (0:Space) R
  have hA : MeasurableSet A := (measurableSet_singleton _).compl
  have hu : MeasurableSet U := Metric.isOpen_ball.measurableSet
  let q := U.indicator g
  have hi : Integrable q := hi.integrable_indicator hu
  let e := homeomorphUnitSphereProd Space
  have he : MeasurePreserving e (volume.comap ((↑) : A → Space)) (σ.prod τ) := by
    simpa [σ, τ, Space] using (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have hq : Integrable (fun x : A => q x) (volume.comap ((↑) : A → Space)) :=
    (integrableOn_iff_comap_subtypeVal hA).1 hi.integrableOn
  let f (p : UnitSphere × Set.Ioi (0:ℝ)) := q (p.2.val • (p.1:Space))
  have ef (p : UnitSphere × Set.Ioi (0:ℝ)) : f p = q ((e.symm p : A):Space) := rfl
  have hf : Integrable f (σ.prod τ) := (he.symm e.toMeasurableEquiv).integrable_comp_of_integrable hq
  have heq : ∫ x, q x = ∫ p, f p ∂σ.prod τ := by
    rw [show (∫ x, q x) = ∫ x : A, q x ∂volume.comap ((↑) : A → Space) by
      rw [integral_subtype_comap hA, show volume.restrict A = volume from restrict_compl_singleton 0]]
    exact ((he.symm e.toMeasurableEquiv).integral_comp e.symm.measurableEmbedding (fun x : A => q x)).symm
  have hs (r : Set.Ioi (0:ℝ)) : (∫ u : UnitSphere, f (u,r) ∂σ) =
      (Set.Iio R).indicator (sphereIntegral g) (r:ℝ) := by
    have hn (u : UnitSphere) : ‖(u:Space)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hm (u : UnitSphere) : (r:ℝ) • (u:Space) ∈ U ↔ (r:ℝ) < R := by
      simp [U, Metric.mem_ball, norm_smul, abs_of_pos (Set.mem_Ioi.mp r.2), hn]
    by_cases h : (r:ℝ) < R
    · simp [f, q, h, hm, sphereIntegral, σ]
    · simp [f, q, h, hm]
  rw [← integral_indicator hu, show (∫ x, U.indicator g x) = _ from heq,
      integral_prod_symm f hf]
  simp_rw [hs]
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  simp only [τ, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
      Real.toNNReal (r^2) • (Set.Iio R).indicator (sphereIntegral g) r)]
    have eqn (r : ℝ) : Real.toNNReal (r^2) • (Set.Iio R).indicator (sphereIntegral g) r =
        (Set.Iio R).indicator (fun s => s^2*sphereIntegral g s) r := by
      by_cases h : r < R <;> simp [Set.indicator, h, NNReal.smul_def, Real.toNNReal_of_nonneg (sq_nonneg r)]
    simp_rw [eqn]
    rw [setIntegral_indicator measurableSet_Iio]
    rfl
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private theorem ball_polar_deriv (g : Space → ℝ) (hg : Continuous g) {R : ℝ} (hr : 0 < R) :
    HasDerivAt (fun r => ∫ x in Metric.ball (0:Space) r, g x) (R^2*sphereIntegral g R) R := by
  have hc := (continuous_id.pow 2).mul (continuous_sphereIntegral g hg)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ:=volume) 0 R)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hr) (fun r h => ball_polar g r h
      ((hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        Metric.ball_subset_closedBall)))

theorem sphere_sinc (v : Space) (t : ℝ) :
    (∫ u : Metric.sphere (0:Space) 1, Real.cos (t * inner ℝ (u:Space) v)
      ∂(volume : Measure Space).toSphere) = 4 * Real.pi * Real.sinc (t * ‖v‖) := by
  let g := fun x => Real.cos (t*x)
  have hg : Continuous g := by unfold g; fun_prop
  have h := (ball_projection_deriv v 1 zero_lt_one g hg).unique
    (ball_polar_deriv _ (hg.comp (by fun_prop : Continuous (fun y : Space => inner ℝ y v))) zero_lt_one)
  simp only [Function.comp_def, sphereIntegral, g, one_smul, one_pow, one_mul, mul_one] at h
  rw [← h]
  have e (x : ℝ) : t*(x*‖v‖) = x*(t*‖v‖) := by ring
  simp_rw [e]
  by_cases hz : t*‖v‖ = 0
  · simp [hz]; ring
  rw [intervalIntegral.integral_comp_mul_right Real.cos hz, integral_cos,
    neg_one_mul,one_mul,Real.sin_neg,Real.sinc_of_ne_zero hz,smul_eq_mul]
  ring

@[expose] def radialBall (R : ℝ) : (ℝ → ℝ) → Space → ℝ := fun f =>
  (Metric.ball (0 : Space) R).indicator (fun x => f ‖x‖)

theorem radialBall_integrable {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    Integrable (radialBall R f) :=
  (((hf.comp continuous_norm).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Space) R)).mono_set Metric.ball_subset_closedBall).integrable_indicator
      Metric.isOpen_ball.measurableSet

theorem radialBall_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ x, radialBall R f x = 4*Real.pi * ∫ t in (0:ℝ)..R, t^2*f t := by
  have he (x : Space) : radialBall R f x = (Iio R).indicator f ‖x‖ := by
    simp [radialBall, Set.indicator, Metric.mem_ball]
  simp_rw [he]
  rw [radial_integral_three, intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [← indicator_mul_right (Iio R) (fun t : ℝ => t^2) f]
  rw [setIntegral_indicator measurableSet_Iio]
  rfl

private def shellFn (r X : ℝ) : ℝ → ℝ := fun t =>
  1 / (2 * Real.sqrt (max ((r-X)^2) (r^2+X^2-2*t)))

private theorem shellFn_integral (r X : ℝ) (hr : 0 < r) (hX : 0 ≤ X) (hne : r ≠ X) :
    (∫ z in -r..r, shellFn r X (z*X)) = r / max X r := by
  by_cases h : X = 0
  · subst X
    simp [shellFn, Real.sqrt_sq hr.le, max_eq_right hr.le]
    field_simp
    ring
  have hx := lt_of_le_of_ne hX (Ne.symm h)
  let P := fun z : ℝ => - Real.sqrt (r^2 + X^2 - 2*(z*X)) / (2*X)
  have hd (z : ℝ) (hz : z ∈ uIcc (-r) r) : HasDerivAt P (shellFn r X (z*X)) z := by
    rw [uIcc_of_le (by linarith)] at hz
    have hb : (r-X)^2 ≤ r^2 + X^2 - 2*(z*X) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) hX]
    have hp := lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hb
    unfold shellFn
    rw [max_eq_right hb]
    unfold P
    convert! (((((hasDerivAt_id' z).mul_const X).const_mul 2).const_sub
      (r^2+X^2)).sqrt hp.ne').neg.div_const (2*X) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    have hc : Continuous (fun z => shellFn r X (z*X)) := by
      have : ∀ z : ℝ, 0 < max ((r-X)^2) (r^2+X^2-2*(z*X)) :=
        fun z => lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (le_max_left ..)
      unfold shellFn
      exact continuous_const.div (g := fun z : ℝ => 2 * Real.sqrt (max ((r-X)^2) (r^2+X^2-2*(z*X))))
        (by fun_prop) (fun z => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (this z)).ne')
    exact hc.intervalIntegrable ..)]
  dsimp only [P]
  rw [show r^2+X^2-2*(r*X) = (r-X)^2 by ring,
      show r^2+X^2-2*(-r*X) = (r+X)^2 by ring,
      Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)]
  rcases le_total X r with hle | hle
  · rw [max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    field_simp
    ring
  · rw [max_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    field_simp
    ring

private theorem shellAvg (x : Space) {r : ℝ} (hr : 0 < r) (hn : r ≠ ‖x‖) :
    r^2 * sphereIntegral (interaction x) r = 2*Real.pi*(r^2 / max ‖x‖ r) := by
  let g := shellFn r ‖x‖
  have hg : Continuous g := by
    have hpos (t : ℝ) : 0 < max ((r-‖x‖)^2) (r^2+‖x‖^2-2*t) :=
      lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) (le_max_left ..)
    unfold g shellFn
    exact continuous_const.div (g := fun t : ℝ => 2 * Real.sqrt (max ((r-‖x‖)^2) (r^2+‖x‖^2-2*t)))
      (by fun_prop) (fun t => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hpos t)).ne')
  have h := (ball_projection_deriv x r hr g hg).unique
    (ball_polar_deriv _ (hg.comp (by fun_prop : Continuous (fun y : Space => inner ℝ y x))) hr)
  have he : sphereIntegral (interaction x) r =
      sphereIntegral (fun y => g (inner ℝ y x)) r := by
    apply integral_congr_ae
    refine .of_forall fun u => ?_
    let y := r • (u:Space)
    have hy : ‖y‖ = r := by
      simp [y, norm_smul, abs_of_pos hr, mem_sphere_zero_iff_norm.mp u.property]
    have hm : inner ℝ y x ≤ r*‖x‖ := by
      rw [← hy]
      exact (le_abs_self _).trans (abs_real_inner_le_norm y x)
    change (1 / (2*‖x-y‖)) = shellFn r ‖x‖ (inner ℝ y x)
    unfold shellFn
    rw [max_eq_right (by linarith : (r-‖x‖)^2 ≤ r^2+‖x‖^2-2*inner ℝ y x),
        show r^2+‖x‖^2-2*inner ℝ y x = ‖x-y‖^2 by
          rw [norm_sub_rev x y, norm_sub_sq_real, hy]; ring, Real.sqrt_sq (norm_nonneg _)]
  simp only [Function.comp_def] at h
  rw [he, ← h]
  unfold g
  rw [shellFn_integral r ‖x‖ hr (norm_nonneg _) hn]
  ring

theorem coulombBall_int (x : Space) (R : ℝ) :
    IntegrableOn (interaction x) (Metric.ball (0:Space) R) := by
  let k (z : Space) := 1 / (2*‖z‖)
  have hi : IntegrableOn k (Metric.ball 0 (‖x‖+R)) := by
    have h := (RieszIntegral.env_int (0 : Space)).integrableOn (s := Metric.ball 0 (‖x‖+R))
    apply (h.const_mul (1 + (‖x‖+R)^3 + |‖x‖+R|)).mono'
    · unfold k
      exact (measurable_const.div (measurable_const.mul measurable_id.norm)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    unfold k RieszIntegral.env
    rw [zero_sub, norm_neg, Real.norm_of_nonneg (by positivity)]
    rcases (norm_nonneg z).eq_or_lt with e|he
    · simp [← e]
    have hh := he.trans hz
    have hc := pow_le_pow_left₀ he.le hz.le 3
    rw [abs_of_pos hh]
    field_simp
    nlinarith [pow_nonneg hh.le 3]
  refine ((hi.integrable_indicator Metric.isOpen_ball.measurableSet).comp_sub_left x).integrableOn.congr_fun
    ?_ Metric.isOpen_ball.measurableSet
  intro y hy
  have hm : x-y ∈ Metric.ball (0:Space) (‖x‖+R) := by
    simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
    exact lt_of_le_of_lt (norm_sub_le x y) (by linarith)
  exact indicator_of_mem hm k

theorem newton_ball (x : Space) {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R) :
    (∫ y, interaction x y * radialBall R f y) =
      2*Real.pi * ∫ t in (0:ℝ)..R, (t^2 / max ‖x‖ t)*f t := by
  have hi : IntegrableOn (fun y => f ‖y‖ * interaction x y) (Metric.ball 0 R) := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Space) R).exists_bound_of_continuousOn
      (hf.comp continuous_norm).continuousOn
    exact Integrable.bdd_mul (coulombBall_int x R) (hf.comp continuous_norm).aestronglyMeasurable
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy =>
        hC y (Metric.ball_subset_closedBall hy))
  unfold radialBall
  simp_rw [mul_comm (interaction x _), ← indicator_mul_left]
  rw [integral_indicator Metric.isOpen_ball.measurableSet, ball_polar _ R hR hi,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  have hn : ∀ᵐ t : ℝ, t ≠ ‖x‖ := by simp [ae_iff]
  filter_upwards [hn] with t ht ht'
  rw [uIoc_of_le hR.le] at ht'
  have hs : sphereIntegral (fun y => f ‖y‖ * interaction x y) t =
      f t * sphereIntegral (interaction x) t := by
    unfold sphereIntegral
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht'.1,
      show ∀ u : UnitSphere, ‖(u:Space)‖ = 1 from fun u => mem_sphere_zero_iff_norm.mp u.2,
      mul_one, integral_const_mul]
  rw [hs]
  linear_combination f t * shellAvg x ht'.1 ht

theorem newton_inside (x : Space) {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ}
    (hR : 0 < R) (hx : ‖x‖ ≤ R) :
    (∫ y, interaction x y * radialBall R f y) =
    2*Real.pi * (((∫ t in (0:ℝ)..‖x‖, t^2*f t) / ‖x‖) + ∫ t in ‖x‖..R, t*f t) := by
  rw [newton_ball x hf hR]
  let G := fun t : ℝ => t^2 / max ‖x‖ t * f t
  have e₁ : EqOn G (fun t => t^2*f t / ‖x‖) (uIcc 0 ‖x‖) := by
    rw [uIcc_of_le (norm_nonneg _)]
    intro t ht
    dsimp [G]
    rw [max_eq_left ht.2]
    ring
  have e₂ : EqOn G (fun t => t*f t) (uIcc ‖x‖ R) := by
    rw [uIcc_of_le hx]
    intro t ht
    dsimp [G]
    rw [max_eq_right ht.1]
    by_cases ht0 : t = 0
    · simp [ht0]
    field_simp
  have i₁ : IntervalIntegrable G volume 0 ‖x‖ :=
    (intervalIntegrable_congr (e₁.mono uIoc_subset_uIcc)).2
      ((by fun_prop : Continuous (fun t => t^2*f t / ‖x‖)).intervalIntegrable ..)
  have i₂ : IntervalIntegrable G volume ‖x‖ R :=
    (intervalIntegrable_congr (e₂.mono uIoc_subset_uIcc)).2
      ((by fun_prop : Continuous (fun t => t*f t)).intervalIntegrable ..)
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    intervalIntegral.integral_congr e₁, intervalIntegral.integral_congr e₂,
    intervalIntegral.integral_div]

theorem newton_outside (x : Space) {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ}
    (hR : 0 < R) (hx : R ≤ ‖x‖) :
    (∫ y, interaction x y * radialBall R f y) = (∫ y, radialBall R f y) / (2*‖x‖) := by
  rw [newton_ball x hf hR, radialBall_integral f hR]
  have e : EqOn (fun t => t^2 / max ‖x‖ t * f t) (fun t => t^2*f t / ‖x‖) (uIcc 0 R) := by
    rw [uIcc_of_le hR.le]
    intro t ht
    dsimp only
    rw [max_eq_left (ht.2.trans hx)]
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_div]
  ring

theorem radial_energy {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, ∫ y, interaction x y * radialBall R f x * radialBall R f y) =
      8*Real.pi^2 * ∫ r in (0:ℝ)..R, r*f r *
        ((∫ t in (0:ℝ)..r, t^2*f t) + r * ∫ t in r..R, t*f t) := by
  let G (r : ℝ) := f r * (2*Real.pi * ((∫ t in (0:ℝ)..r, t^2*f t) / r + ∫ t in r..R, t*f t))
  have e (x : Space) :
      (∫ y, interaction x y * radialBall R f x * radialBall R f y) = radialBall R G x := by
    simp_rw [mul_comm (interaction x _) (radialBall R f x), mul_assoc, integral_const_mul]
    by_cases hx : x ∈ Metric.ball (0:Space) R
    · rw [newton_inside x hf hR (by simpa [Metric.mem_ball] using
        (show dist x 0 ≤ R from (Metric.mem_ball.mp hx).le))]
      simp [radialBall, hx, G]
    · simp [radialBall, hx]
  simp_rw [e]
  rw [radialBall_integral G hR, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  refine .of_forall fun r hr => ?_
  rw [uIoc_of_le hR.le] at hr
  have := hr.1.ne'
  dsimp [G]
  field_simp
  ring

end
end FormalChemResearch.PerdewSunFx.Sharp
