module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearHeatEnergy

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.SublinearCoulomb
open MeasureTheory Universal Real
noncomputable section
set_option maxHeartbeats 450000

theorem heat_constant {v a b d g : ℝ}
    (hv : v^2 ≤ 4*a*b) (ha : 4*π*a = d) (hb : 2*b ≤ g) (hp : 0 ≤ a) :
    v^2 ≤ d/(2*π)*g := by
  rw [← ha,show 4*π*a/(2*π) = 2*a by field_simp; ring]
  linarith only [hv,mul_le_mul_of_nonneg_left hb hp]

theorem heat_pairing_bound {μ ν : Measure Position} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : finite μ ν) {v b g : ℝ}
    (hv : v^2 ≤ 4*(∫ t in Set.Ioi (0:ℝ), ∫ x,
      (heatMeasure t μ x - heatMeasure t ν x)^2)*b) (hb : 2*b ≤ g) :
    |v| ≤ √(D μ ν / (2*π)) * √g := by
  have hd := signed_positive h
  rw [heat_energy h] at hv
  have he := heat_constant hv (mul_div_cancel₀ (D μ ν) (by positivity : (4*π) ≠ 0)) hb
    (by positivity)
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt he


open Screening OAI.CoulombAtom Filter
open scoped Topology ContDiff Convolution

variable {μ ν : Measure Position} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem mixed_profile {ρ : Measure Position} [IsFiniteMeasure ρ] {A : ℝ}
    (hp : BoundedPotential ρ A) :
    Integrable (pairing μ ρ) τ ∧ cross μ ρ = ∫ q, pairing μ ρ q ∂τ := by
  apply represent μ ρ _ hp.integrable_prod
  refine (Measure.ae_prod_iff_ae_ae (p := fun p : Position × Position => p.1 ≠ p.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr ?_
  exact ae_of_all _ fun x => (hp.diffuse x).mono fun _ hy => hy.symm

def mixed (μ ν ρ σ : Measure Position) (q : Param) :=
  weight q.1 * (profile μ q - profile ν q) * (profile ρ q - profile σ q)

theorem polarized {ρ σ : Measure Position} [IsFiniteMeasure ρ] [IsFiniteMeasure σ] {A B : ℝ}
    (hp : BoundedPotential ρ A) (hn : BoundedPotential σ B) :
    Integrable (mixed μ ν ρ σ) τ ∧
    (∫ q, mixed μ ν ρ σ q ∂τ) = (cross μ ρ - cross μ σ) - (cross ν ρ - cross ν σ) := by
  obtain ⟨ha,ha'⟩ := mixed_profile (μ := μ) hp
  obtain ⟨hb,hb'⟩ := mixed_profile (μ := μ) hn
  obtain ⟨hc,hc'⟩ := mixed_profile (μ := ν) hp
  obtain ⟨hd,hd'⟩ := mixed_profile (μ := ν) hn
  have eq : mixed μ ν ρ σ = fun q =>
      pairing μ ρ q - pairing μ σ q - (pairing ν ρ q - pairing ν σ q) := by
    funext q
    unfold mixed pairing
    ring
  rw [eq]
  refine ⟨(ha.sub hb).sub (hc.sub hd),?_⟩
  have h₁ : Integrable (fun q => pairing μ ρ q - pairing μ σ q) τ := ha.sub hb
  have h₂ : Integrable (fun q => pairing ν ρ q - pairing ν σ q) τ := hc.sub hd
  rw [integral_sub h₁ h₂,integral_sub ha hb,integral_sub hc hd,
    ha',hb',hc',hd']

theorem coulomb_cauchy (h : finite μ ν)
    {ρ σ : Measure Position} [IsFiniteMeasure ρ] [IsFiniteMeasure σ] {A B : ℝ}
    (hp : BoundedPotential ρ A) (hn : BoundedPotential σ B) :
    ((cross μ ρ - cross μ σ) - (cross ν ρ - cross ν σ))^2 ≤ 4 * D μ ν * D ρ σ := by
  obtain ⟨ha,ea⟩ := signed_representation h
  obtain ⟨hb,eb⟩ := signed_representation (hp.finite hn)
  obtain ⟨hc,ec⟩ := polarized (μ := μ) (ν := ν) hp hn
  have hq (t : ℝ) :
      0 ≤ (2*D μ ν)*(t*t) + (2*((cross μ ρ-cross μ σ)-(cross ν ρ-cross ν σ)))*t + 2*D ρ σ := by
    rw [← ea,← eb,← ec,← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (ha.mul_const _) ((hc.const_mul 2).mul_const _),
      ← integral_add ((ha.mul_const _).fun_add ((hc.const_mul 2).mul_const _)) hb]
    refine integral_nonneg fun q => ?_
    have hw : 0 ≤ weight q.1 := by unfold weight; positivity
    simp only [Pi.zero_apply]
    unfold signedProfile mixed
    linear_combination mul_nonneg hw (sq_nonneg
      ((profile μ q-profile ν q)*t+(profile ρ q-profile σ q)))
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

theorem dual_smooth (hf : finite μ ν) {F : Position → ℝ} (h : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) :
    |(∫ y, F y ∂μ) - ∫ y, F y ∂ν| ≤ √(D μ ν/(2*π)) * √(∫ y, ‖fderiv ℝ F y‖^2) := by
  let g := negLap F
  let ρ := source (posPart g)
  let σ := source (negPart g)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parts (negLap_cont h) (negLap_compact hc)
  have : IsFiniteMeasure ρ := source_finite h₁ h₃ (pos_nn _)
  have : IsFiniteMeasure σ := source_finite h₂ h₄ (neg_nn _)
  obtain ⟨A,hp⟩ := source_bound h₁ h₃ (pos_nn _)
  obtain ⟨B,hn⟩ := source_bound h₂ h₄ (neg_nn _)
  have e (m : Measure Position) [IsFiniteMeasure m] :
      cross m ρ - cross m σ = 4*π * ∫ x, F x ∂m := by
    rw [cross_potential hp,cross_potential hn,← integral_sub (potential_integrable hp)
      (potential_integrable hn),← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (potential_lap h hc))
  have hi := coulomb_cauchy hf hp hn
  rw [e μ,e ν,source_energy h hc,← mul_sub,mul_pow] at hi
  have hd := signed_positive hf
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply le_of_mul_le_mul_left _ (show 0 < (4*π)^2 by positivity)
  exact hi.trans_eq (by field_simp; ring)


def derivAlong (F : Position → ℝ) (i : Fin 3) (x : Position) :=
  lineDeriv ℝ F x (spaceDirections i)

variable {F : Position → ℝ} {L : NNReal}

theorem derivAlong_mem (h : LipschitzWith L F) (hc : HasCompactSupport F) (i : Fin 3) :
    MemLp (derivAlong F i) 2 := by
  have hk := (dcoord_compact hc i).isCompact
  have hm := memLp_indicator_const (μ := volume) 2 hk.measurableSet.nullMeasurableSet
    ((L : ℝ)*‖spaceDirections i‖) (Or.inr hk.measure_lt_top.ne)
  refine hm.mono' (measurable_lineDeriv h.continuous).aestronglyMeasurable ?_
  filter_upwards [h.ae_differentiableAt (μ := volume)] with x hx
  by_cases he : x ∈ tsupport (dcoord i F)
  · rw [Set.indicator_of_mem he]
    exact norm_lineDeriv_le_of_lipschitz ℝ h
  rw [Set.indicator_of_notMem he,derivAlong,hx.lineDeriv_eq_fderiv]
  change ‖dcoord i F x‖ ≤ 0
  rw [image_eq_zero_of_notMem_tsupport he,norm_zero]

theorem gradient_integral (h : LipschitzWith L F) (hc : HasCompactSupport F) :
    (∫ y, ‖fderiv ℝ F y‖^2) = ∑ i, ∫ y, (derivAlong F i y)^2 := by
  rw [← integral_finsetSum _ (fun i _ => (derivAlong_mem h hc i).integrable_sq)]
  apply integral_congr_ae
  filter_upwards [h.ae_differentiableAt (μ := volume)] with y hy
  simp only [derivAlong,hy.lineDeriv_eq_fderiv]
  exact (grad_sq F y).symm

def smoothed (F : Position → ℝ) (n : ℕ) :=
  (shrinkingBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] F

theorem smoothed_regular (h : LipschitzWith L F) (hc : HasCompactSupport F) (n : ℕ) :
    ContDiff ℝ ∞ (smoothed F n) ∧ HasCompactSupport (smoothed F n) :=
  ⟨(shrinkingBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (shrinkingBump n).contDiff_normed h.continuous.locallyIntegrable,
    (shrinkingBump n).hasCompactSupport_normed.convolution _ hc⟩

theorem smoothed_grad (h : LipschitzWith L F) (hc : HasCompactSupport F) (n : ℕ) :
    (∫ x, ‖fderiv ℝ (smoothed F n) x‖^2) ≤ ∫ x, ‖fderiv ℝ F x‖^2 := by
  let k : Position → ℝ := (shrinkingBump n).normed volume
  have hk : ContDiff ℝ ∞ k := (shrinkingBump n).contDiff_normed
  have hc' : HasCompactSupport k := (shrinkingBump n).hasCompactSupport_normed
  obtain ⟨hs,hsc⟩ := smoothed_regular h hc n
  obtain ⟨D,hd⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsc hs (by simp)
  rw [gradient_integral hd hsc,gradient_integral h hc]
  refine Finset.sum_le_sum fun i _ => ?_
  let g := fun x => (derivAlong F i x : ℂ)
  have hg : MemLp g 2 := (derivAlong_mem h hc i).ofReal
  have he (x) : (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) x =
      (derivAlong (smoothed F n) i x : ℂ) := by
    rw [derivAlong,(hs.differentiable (by simp) x).lineDeriv_eq_fderiv]
    unfold smoothed
    rw [mollified_lipschitz_derivative hk hc' h]
    change (∫ y, k y • g (x-y)) = ((∫ y, k y * derivAlong F i (x-y) : ℝ) : ℂ)
    rw [← integral_complex_ofReal]
    simp only [g,Complex.real_smul,Complex.ofReal_mul]
  have hi := (convolution_l2_contraction hk.continuous hc' (shrinkingBump n).nonneg_normed
    (shrinkingBump n).integral_normed hg).2
  simp only [he,g,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hi
  exact hi

theorem smoothed_test (h : LipschitzWith L F) (hc : HasCompactSupport F)
    (ρ : Measure Position) [IsFiniteMeasure ρ] :
    Tendsto (fun n => ∫ x, smoothed F n x ∂ρ) atTop (𝓝 (∫ x, F x ∂ρ)) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous h.continuous
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (smoothed_regular h hc n).1.continuous.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact convolution_bounded
      ((show ContDiff ℝ ∞ ((shrinkingBump (E := Position) n).normed volume) from
        (shrinkingBump n).contDiff_normed).continuous.integrable_of_hasCompactSupport
        (shrinkingBump n).hasCompactSupport_normed)
      (shrinkingBump n).nonneg_normed (shrinkingBump n).integral_normed hB x
  exact ContDiffBump.convolution_tendsto_right_of_continuous shrinkingBump_tendsto h.continuous x

theorem coulomb_dual (hf : finite μ ν) (hc : HasCompactSupport F) (h : LipschitzWith L F) :
    |(∫ y, F y ∂μ) - ∫ y, F y ∂ν| ≤ √(D μ ν/(2*π)) * √(∫ y, ‖fderiv ℝ F y‖^2) := by
  apply le_of_tendsto' ((smoothed_test h hc μ).sub (smoothed_test h hc ν)).abs
  intro n
  obtain ⟨hs,hsc⟩ := smoothed_regular h hc n
  exact (dual_smooth hf hs hsc).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (smoothed_grad h hc n)) (by positivity))


def rate (t : ℝ) := (Real.sqrt (8*t))⁻¹

theorem rate_sq {t : ℝ} (ht : 0 < t) : (rate t)^2 = (8*t)⁻¹ := by
  rw [rate,inv_pow,Real.sq_sqrt (by positivity)]

theorem rate_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt rate (-4 * (rate t)^3) t := by
  have h := (((hasDerivAt_id' t).const_mul 8).sqrt (by dsimp; positivity)).inv
    (by dsimp; positivity)
  convert h using 1
  · rfl
  unfold rate
  field_simp
  ring

theorem heat_mean (F : Position → ℝ) (x : Position) {t : ℝ} (ht : 0 < t) :
    heat (2*t) F x = (√π)⁻¹^3 * gaussianMean x F (rate t) := by
  have hc : √((1/(4*π*(2*t)))^3) = (√π)⁻¹^3 * (rate t)^3 := by
    rw [← mul_pow]
    refine Real.sqrt_eq_iff_eq_sq (by positivity) (by unfold rate; positivity) |>.mpr ?_
    rw [← pow_mul, mul_comm (3:ℕ), pow_mul,mul_pow,inv_pow,Real.sq_sqrt pi_pos.le,rate_sq ht]
    congr 1
    field_simp
    ring
  unfold heat heatKernel gaussianMean gauss
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [hc,rate_sq ht,show -((4*(2*t))⁻¹)*‖y-x‖^2 = -‖y-x‖^2*(8*t)⁻¹ by
    rw [show 4*(2*t) = 8*t by ring]; ring]
  ring

theorem heat_twice_derivative (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (x : Position) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heat (2*s) F x) (-2 * heat (2*t) (negLap F) x) t := by
  have hd := ((mean_derivative h hc x (rate t)).comp t
    (rate_deriv ht)).const_mul ((√π)⁻¹^3)
  rw [heat_mean _ _ ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (show (fun s => heat (2*s) F x) =ᶠ[𝓝 t]
    (fun s => (√π)⁻¹^3 * (gaussianMean x F ∘ rate) s) by
      filter_upwards [lt_mem_nhds ht] with s hs using heat_mean _ _ hs)
  convert hd using 1
  unfold gaussianMean
  simp only [mul_left_comm (negLap F _) (rate t ^ 3),integral_const_mul]
  ring

theorem heat_measurable {g : Position → ℝ} (hg : Continuous g) {t : ℝ} (_ht : 0 < t) :
    Measurable (heat t g) := by
  have hm : Continuous (fun p : Position × Position => heatKernel t p.1 p.2 * g p.2) := by
    unfold heatKernel
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem heat_bound {g : Position → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) (x : Position) :
    ‖heat s g x‖ ≤ √((1/(4*π*t))^3) * ∫ y, ‖g y‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hg.integrable_of_hasCompactSupport hc).norm.const_mul _) (ae_of_all _ fun y => ?_)
  have hs' := ht.trans_le hs
  rw [norm_mul,heatKernel,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (sq_nonneg _)))).trans
  exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity))) 3)

theorem heat_integral_deriv (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    {t : ℝ} (ht : 0 < t) (μ : Measure Position) [IsFiniteMeasure μ] :
    HasDerivAt (fun s => ∫ x, heat (2*s) F x ∂μ)
      (-2 * ∫ x, heat (2*t) (negLap F) x ∂μ) t := by
  let B := 2 * (√((1/(4*π*t))^3) * ∫ y, ‖negLap F y‖)
  have hi : Integrable (heat (2*t) F) μ := by
    refine (integrable_const _).mono' (heat_measurable h.continuous (by positivity)).aestronglyMeasurable
      (ae_of_all _ fun x => heat_bound h.continuous hc ht (by linarith) x)
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s => heat (2*s) F)
    (F' := fun s x => -2 * heat (2*s) (negLap F) x) (Ioi_mem_nhds (by linarith : t/2 < t))
    ?_ hi ?_ ?_ (integrable_const B) ?_).2
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (heat_measurable h.continuous (by positivity)).aestronglyMeasurable
  · exact (measurable_const.mul (heat_measurable (negLap_cont h) (by positivity))).aestronglyMeasurable
  · refine ae_of_all _ fun x s hs => ?_
    change t/2 < s at hs
    rw [norm_mul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (heat_bound (negLap_cont h) (negLap_compact hc)
      ht (by linarith) x) (by norm_num)
  exact ae_of_all _ fun x s hs => heat_twice_derivative h hc x
    (lt_trans (by positivity : 0 < t/2) hs)

end
end AtomicIonization.Unconditional.SublinearCoulomb
