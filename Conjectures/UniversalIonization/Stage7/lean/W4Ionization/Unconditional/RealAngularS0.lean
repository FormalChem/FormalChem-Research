import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealWeightedRemoval
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRadialIndex

namespace W4Ionization.Unconditional
open MeasureTheory Filter Set OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

namespace Angular

private theorem primitive_deriv {h : ℝ → ℝ} (hc : Continuous h) (x : ℝ) :
    HasDerivAt (fun t => ∫ s in (-1 : ℝ)..t, h s) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem integrate_sos {F B : ℝ → ℝ} (hf : Continuous F) (hb : Continuous B)
    (hl : B (-1) = 0) (hr : B 1 = 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ b, HasDerivAt B b t ∧ 0 ≤ F t + b) :
    0 ≤ ∫ t in Icc (-1 : ℝ) 1, F t := by
  let P (x : ℝ) := (∫ s in (-1 : ℝ)..x, F s) + B x
  have hm : MonotoneOn P (Icc (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..)
      ((continuous_iff_continuousAt.mpr fun x => (primitive_deriv hf x).continuousAt).add
        hb).continuousOn ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,h,_⟩ := hd t ht
      exact ((primitive_deriv hf t).add h).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,h,hb⟩ := hd t ht
      exact hb.trans_eq ((primitive_deriv hf t).add h).deriv.symm
  have h := hm (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  simpa [P,hl,hr,intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
    integral_Icc_eq_integral_Ioc] using h

/-- The axial mode. The two divided differences extend H/(1-t²) to the poles. -/
theorem axial_sos {h E : ℝ → ℝ} (hc : Continuous h) (he : Continuous E)
    (hz : (∫ t in Icc (-1 : ℝ) 1, h t) = 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ d, HasDerivAt h d t ∧ (1-t^2)*d^2 ≤ E t) :
    2 * (∫ t in Icc (-1 : ℝ) 1, (h t)^2) ≤ ∫ t in Icc (-1 : ℝ) 1, E t := by
  let H (x : ℝ) := ∫ s in (-1 : ℝ)..x, h s
  have hh (t) : HasDerivAt H (h t) t := primitive_deriv hc t
  have hl : H (-1) = 0 := by simp [H]
  have hr : H 1 = 0 := by
    simpa [H, intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
      integral_Icc_eq_integral_Ioc] using hz
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  have ds (x) : Continuous (dslope H x) :=
    continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
      ⟨hH.continuousOn,(hh x).differentiableAt⟩)
  let B := fun t => 4*h t*H t + 2*t*H t*(dslope H (-1) t - dslope H 1 t)
  rw [← sub_nonneg, ← integral_const_mul, ← integral_sub (he.integrableOn_Icc)
    ((show Continuous fun t => (h t)^2 from hc.pow 2).integrableOn_Icc.const_mul _)]
  refine integrate_sos (B := B) (by fun_prop)
    (by have := ds (-1); have := ds 1; unfold B; fun_prop)
    (by simp [B,hl]) (by simp [B,hr]) ?_
  intro t ht
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  obtain ⟨d,hd,hde⟩ := hd t ht
  have hb : B =ᶠ[𝓝 t] fun x => 4*h x*H x + 4*x*(H x)^2/(1-x^2) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have h1 := hx.1.ne'
    have h2 := hx.2.ne
    have h3 : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    simp only [B,dslope_of_ne _ h1,dslope_of_ne _ h2,slope_def_module,hl,hr,
      smul_eq_mul,sub_zero]
    field_simp
    ring
  have hB := (((hd.const_mul 4).mul (hh t)).add
    ((((hasDerivAt_id' t).const_mul 4).mul ((hh t).pow 2)).div
      (((hasDerivAt_id' t).pow 2).const_sub 1) ha.ne')).congr_of_eventuallyEq hb
  refine ⟨_, hB, ?_⟩
  have hs := add_nonneg (mul_nonneg ha.le (sq_nonneg (d + 2*H t/(1-t^2))))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg (h t + 2*t*H t/(1-t^2))))
  convert add_nonneg (sub_nonneg.mpr hde) hs using 1
  simp only [Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring

/-- The nonconstant longitude modes. The residual is (m²-1) h²/(1-t²). -/
theorem nonzero_sos {h E : ℝ → ℝ} {m : ℝ} (hm : 1 ≤ m^2)
    (hc : Continuous h) (he : Continuous E) (hl : h (-1) = 0) (hr : h 1 = 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ d, HasDerivAt h d t ∧
      (1-t^2)*d^2 + m^2/(1-t^2)*(h t)^2 ≤ E t) :
    2 * (∫ t in Icc (-1 : ℝ) 1, (h t)^2) ≤ ∫ t in Icc (-1 : ℝ) 1, E t := by
  let B := fun t => t*(h t)^2
  rw [← sub_nonneg, ← integral_const_mul, ← integral_sub he.integrableOn_Icc
    ((show Continuous fun t => (h t)^2 from hc.pow 2).integrableOn_Icc.const_mul _)]
  refine integrate_sos (B := B) (by fun_prop) (by unfold B; fun_prop)
    (by simp [B,hl]) (by simp [B,hr]) ?_
  intro t ht
  obtain ⟨d,hd,hde⟩ := hd t ht
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  refine ⟨_, (hasDerivAt_id' t).mul (hd.pow 2), ?_⟩
  have hs := add_nonneg (mul_nonneg ha.le (sq_nonneg (d + t*h t/(1-t^2))))
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hm) ha.le) (sq_nonneg (h t)))
  convert add_nonneg (sub_nonneg.mpr hde) hs using 1
  field_simp
  ring

private lemma lng_lt : -Real.pi < Real.pi := neg_lt_self Real.pi_pos

private theorem mode_bound {h b c : ℝ → ℂ} {m : ℤ}
    (hh : Continuous h) (hb : Continuous b) (hc : Continuous c)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt h ((Real.sqrt (1-t^2))⁻¹ • b t) t)
    (hz : m = 0 → (∫ t in (Icc (-1 : ℝ) 1), h t) = 0)
    (hp : m ≠ 0 → h (-1) = 0 ∧ h 1 = 0)
    (hm : m ≠ 0 → ∀ t ∈ Ioo (-1 : ℝ) 1,
      (m:ℝ) • h t = Real.sqrt (1-t^2) • c t) :
    2 * (∫ t in (Icc (-1 : ℝ) 1), ‖h t‖^2) ≤ (∫ t in (Icc (-1 : ℝ) 1), ‖b t‖^2) + ∫ t in (Icc (-1 : ℝ) 1), ‖c t‖^2 := by
  let A (p : ℂ →L[ℝ] ℝ) (t : ℝ) := (p (b t))^2 + (p (c t))^2
  have hv (p : ℂ →L[ℝ] ℝ) : 2 * (∫ t in (Icc (-1 : ℝ) 1), (p (h t))^2) ≤ ∫ t in (Icc (-1 : ℝ) 1), A p t := by
    have h1 (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
        ∃ d, HasDerivAt (fun s => p (h s)) d t ∧ (1-t^2)*d^2 = (p (b t))^2 := by
      have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
      refine ⟨_,p.hasFDerivAt.comp_hasDerivAt t (hd t ht),?_⟩
      rw [map_smul,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt ha.le]
      field_simp
    by_cases h0 : m = 0
    · refine axial_sos (by fun_prop) (by unfold A; fun_prop) ?_ ?_
      · rw [p.integral_comp_comm hh.integrableOn_Icc,hz h0,map_zero]
      intro t ht
      obtain ⟨d,hd,he⟩ := h1 t ht
      exact ⟨d,hd,he.le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    · have h2 : 1 ≤ (m : ℝ)^2 := by
        have hh' : 1 ≤ m^2 := by have : 0 < m^2 := sq_pos_of_ne_zero h0; omega
        exact_mod_cast hh'
      refine nonzero_sos h2 (by fun_prop) (by unfold A; fun_prop)
        (by simp [(hp h0).1]) (by simp [(hp h0).2]) ?_
      intro t ht
      obtain ⟨d,hd,he⟩ := h1 t ht
      refine ⟨d,hd,?_⟩
      rw [he]
      have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
      have H := congrArg p (hm h0 t ht)
      simp only [map_smul, smul_eq_mul] at H
      unfold A
      rw [div_mul_eq_mul_div, ← mul_pow, H, mul_pow, Real.sq_sqrt ha.le,
        mul_div_cancel_left₀ _ ha.ne']
  have H := add_le_add (hv Complex.reCLM) (hv Complex.imCLM)
  have hi (p : ℂ →L[ℝ] ℝ) : IntegrableOn (A p) (Icc (-1 : ℝ) 1) :=
    Continuous.integrableOn_Icc (by unfold A; fun_prop)
  have i2 (p : ℂ →L[ℝ] ℝ) : IntegrableOn (fun t => p (h t)^2) (Icc (-1 : ℝ) 1) :=
    Continuous.integrableOn_Icc (by fun_prop)
  rw [← mul_add, ← integral_add (i2 _) (i2 _), ← integral_add (hi _) (hi _)] at H
  rw [← integral_add (Continuous.integrableOn_Icc (by fun_prop))
    (Continuous.integrableOn_Icc (by fun_prop))]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simpa only [A, Complex.sq_norm,Complex.normSq_apply, Complex.reCLM_apply,Complex.imCLM_apply,
    sq,add_assoc,add_left_comm,add_comm] using H

private def coeff (F : ℝ → ℝ → ℂ) (m : ℤ) (t : ℝ) := fourierCoeffOn lng_lt (F t) m

private lemma slice_cont {E : Type} [TopologicalSpace E] {F : ℝ → ℝ → E}
    (hf : Continuous (Function.uncurry F)) (t : ℝ) : Continuous (F t) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma coeff_cont {F : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry F)) (m : ℤ) :
    Continuous (coeff F m) := by
  have : Fact (0 < Real.pi - -Real.pi) := ⟨sub_pos.mpr lng_lt⟩
  change Continuous (fun t => coeff F m t)
  simp only [coeff,fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le lng_lt.le,
    ← integral_Icc_eq_integral_Ioc]
  apply Continuous.const_smul
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  change Continuous (fun p : ℝ × ℝ =>
    fourier (-m) (p.2 : AddCircle (Real.pi - -Real.pi)) • Function.uncurry F p)
  fun_prop

theorem integral_nonneg_series {ι X : Type} [Countable ι] [MeasurableSpace X]
    {μ : Measure X} {F : ι → X → ℝ} {g : X → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) (hn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ F i x)
    (hg : Integrable g μ) (hs : ∀ᵐ x ∂μ, HasSum (fun i => F i x) (g x)) :
    HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, g x ∂μ) :=
  hasSum_integral_of_dominated_convergence F hF
    (fun i => (hn i).mono fun _ hx => (Real.norm_of_nonneg hx).le)
    (hs.mono fun _ h => h.summable) (hg.congr (hs.mono fun _ h => h.tsum_eq.symm)) hs

def sphereInt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → ℝ → E) : E :=
  ∫ t in Icc (-1 : ℝ) 1, ∫ φ in Icc (-Real.pi) Real.pi, f t φ

private lemma coeff_parseval {F : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry F)) :
    HasSum (fun m => ∫ t in (Icc (-1 : ℝ) 1), ‖coeff F m t‖^2)
      ((Real.pi - -Real.pi)⁻¹ * sphereInt (fun t x => ‖F t x‖^2)) := by
  unfold sphereInt
  rw [← integral_const_mul]
  refine integral_nonneg_series (fun m => ((coeff_cont hf m).norm.pow 2).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => sq_nonneg _) ?_ ?_
  · apply Integrable.const_mul
    apply Continuous.integrableOn_Icc
    exact continuous_parametric_integral_of_continuous (hf.norm.pow 2) isCompact_Icc
  refine Eventually.of_forall fun t => ?_
  have h := slice_cont hf t
  have hm : MemLp (F t) 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
      ((h.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simpa only [coeff,smul_eq_mul,intervalIntegral.integral_of_le lng_lt.le,
    integral_Icc_eq_integral_Ioc] using hasSum_sq_fourierCoeffOn lng_lt hm

private lemma longitude_coeff {f c : ℝ → ℂ} {m : ℤ} (hm : m ≠ 0) (s : ℝ)
    (hc : Continuous c) (hper : f Real.pi = f (-Real.pi))
    (hd : ∀ x, HasDerivAt f (s • c x) x) :
    (m : ℝ) • fourierCoeffOn lng_lt f m =
      s • (-Complex.I * fourierCoeffOn lng_lt c m) := by
  have h := fourierCoeffOn_of_hasDerivAt (hab := lng_lt) hm (fun x _ => hd x)
    ((hc.const_smul s).intervalIntegrable ..)
  simp only [hper, sub_self, mul_zero, zero_sub, Complex.real_smul,
    fourierCoeffOn.const_mul,Complex.ofReal_neg,Complex.ofReal_intCast] at h ⊢
  rw [h]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  field_simp
  simp [Complex.I_sq]
  ring_nf
  simp

private lemma latitude_coeff {f b : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) (hb : Continuous (Function.uncurry b))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x,
      HasDerivAt (fun u => f u x) ((Real.sqrt (1-t^2))⁻¹ • b t x) t)
    (m : ℤ) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (coeff f m) ((Real.sqrt (1-t^2))⁻¹ • coeff b m t) t := by
  have : Fact (0 < Real.pi - -Real.pi) := ⟨sub_pos.mpr lng_lt⟩
  let w := fun x : ℝ => fourier (-m) (x : AddCircle (Real.pi - -Real.pi))
  have hw : Continuous w := by unfold w; fun_prop
  let F := fun u x => w x * f u x
  let G := fun u x => (Real.sqrt (1-u^2))⁻¹ • (w x * b u x)
  have hF (u) : Continuous (F u) := hw.mul (slice_cont hf u)
  have hG (u) : Continuous (G u) := (hw.mul (slice_cont hb u)).const_smul (Real.sqrt (1-u^2))⁻¹
  obtain ⟨K,hKc,hKt,hK⟩ := exists_compact_subset isOpen_Ioo ht
  rw [mem_interior_iff_mem_nhds] at hKt
  have hC : ContinuousOn (Function.uncurry G) (K ×ˢ (Icc (-Real.pi) Real.pi)) := by
    have hn : ∀ p ∈ K ×ˢ (Icc (-Real.pi) Real.pi), Real.sqrt (1-p.1^2) ≠ 0 := by
      intro p hp
      have h := hK hp.1
      exact (Real.sqrt_pos.mpr (show 0 < 1-p.1^2 by nlinarith [h.1,h.2])).ne'
    change ContinuousOn (fun p : ℝ × ℝ => (Real.sqrt (1-p.1^2))⁻¹ •
      (w p.2 * Function.uncurry b p)) _
    exact ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) hn)
      (((hw.comp continuous_snd).mul hb).continuousOn)
  obtain ⟨C,hC⟩ := (hKc.prod (isCompact_Icc (a := -Real.pi) (b := Real.pi))).exists_bound_of_continuousOn hC
  have hg := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (-Real.pi) Real.pi)) (F := F) (F' := G) (bound := fun _ => C) hKt
    (Eventually.of_forall fun u => (hF u).aestronglyMeasurable) (hF t).integrableOn_Icc
    (hG t).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx u hu => hC (u,x) ⟨hu,hx⟩)
    (integrable_const _) (Eventually.of_forall fun x u hu => by
      simpa only [G, F, mul_smul_comm] using (hd u (hK hu) x).const_mul (w x))).2
  change HasDerivAt (fun u => coeff f m u) _ _
  simp only [coeff,fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le lng_lt.le,
    ← integral_Icc_eq_integral_Ioc, smul_eq_mul]
  simp only [G,integral_smul] at hg
  rw [smul_comm]
  exact hg.const_smul (1 / (Real.pi - -Real.pi))

/-- Sharp Poincaré inequality in the area coordinates t = cos θ and longitude φ.
The arguments b and c are derivatives along the two orthonormal tangent vectors. -/
theorem sphere_poincare {f b c : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hb : Continuous (Function.uncurry b)) (hc : Continuous (Function.uncurry c))
    (hmean : sphereInt f = 0)
    (hper : ∀ t ∈ (Icc (-1 : ℝ) 1), f t Real.pi = f t (-Real.pi))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x,
      HasDerivAt (fun u => f u x) ((Real.sqrt (1-t^2))⁻¹ • b t x) t)
    (hφ : ∀ t ∈ (Icc (-1 : ℝ) 1), ∀ x, HasDerivAt (f t) (Real.sqrt (1-t^2) • c t x) x) :
    2 * sphereInt (fun t x => ‖f t x‖^2) ≤
      sphereInt (fun t x => ‖b t x‖^2) + sphereInt (fun t x => ‖c t x‖^2) := by
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (sub_pos.mpr lng_lt))
  rw [mul_left_comm, mul_add]
  refine hasSum_le ?_ ((coeff_parseval hf).mul_left 2)
    ((coeff_parseval hb).add (coeff_parseval hc))
  intro m
  let C := fun t => -Complex.I * coeff c m t
  have hc' : Continuous C := continuous_const.mul (coeff_cont hc m)
  have hm (h : m ≠ 0) (t) (ht : t ∈ (Icc (-1 : ℝ) 1)) :
      (m : ℝ) • coeff f m t = Real.sqrt (1-t^2) • C t :=
    longitude_coeff h _ (slice_cont hc t) (hper t ht) (hφ t ht)
  have hi : (∫ t in (Icc (-1 : ℝ) 1), ‖coeff c m t‖^2) = (∫ t in (Icc (-1 : ℝ) 1), ‖C t‖^2) := by
    simp [C]
  rw [hi]
  refine mode_bound (m := m) (coeff_cont hf m) (coeff_cont hb m) hc'
    (latitude_coeff hf hb hd m) ?_ ?_ (fun h t ht => hm h t (Ioo_subset_Icc_self ht))
  · rintro rfl
    simp only [coeff,fourierCoeffOn_eq_integral,neg_zero,fourier_zero,
      one_smul,intervalIntegral.integral_of_le lng_lt.le, ← integral_Icc_eq_integral_Ioc,
      integral_smul]
    unfold sphereInt at hmean
    rw [hmean,smul_zero]
  · intro h
    constructor
    · simpa [h] using hm h (-1) (by norm_num)
    · simpa [h] using hm h 1 (by norm_num)

section Parametric

variable {X Y E T : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E] [TopologicalSpace T] [T2Space T] [MeasurableSpace T] [OpensMeasurableSpace T]
  [SecondCountableTopology T] {μ : Measure T} {K : Set T}
  {g : T → ℂ} {a : T → Y} {F : X × Y → E}

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
private lemma w_integrable (hK : IsCompact K) (hg : IntegrableOn g K μ)
    {f : T → E} (hf : Continuous f) :
    IntegrableOn (fun t => g t • f t) K μ := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine (hg.norm.mul_const C).mono' (hg.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)

def firstPartial (F : X × Y → E) (z : X × Y) : X →L[ℝ] E :=
  (fderiv ℝ F z).comp (.inl ℝ X Y)

omit [CompleteSpace E] in
theorem integral_partial (hK : IsCompact K) (hg : IntegrableOn g K μ)
    (ha : Continuous a) (hF : ContDiff ℝ ∞ F) (x : X) :
    HasFDerivAt (fun u => ∫ t in K, g t • F (u,a t) ∂μ)
      (∫ t in K, g t • firstPartial F (x,a t) ∂μ) x := by
  have hD : Continuous (firstPartial F) :=
    (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  have hf (u : X) := w_integrable hK hg (hF.continuous.comp (continuous_const (y:=u) |>.prodMk ha))
  have hdf (u : X) := w_integrable hK hg (hD.comp (continuous_const (y:=u) |>.prodMk ha))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
    (hD.comp (continuous_fst.prodMk (ha.comp continuous_snd))).continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u t => g t • F (u,a t)) (F' := fun u t => g t • firstPartial F (u,a t))
    (Metric.closedBall_mem_nhds x zero_lt_one) (Eventually.of_forall fun u =>
      (hf u).aestronglyMeasurable) (hf x) (hdf x).aestronglyMeasurable
      ?_ (hg.norm.mul_const C) ?_
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht u hu
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (u,t) ⟨hu,ht⟩) (norm_nonneg _)
  · refine Eventually.of_forall fun t u _ => ?_
    have h : HasFDerivAt (fun y : X => (y,a t)) (.inl ℝ X Y) u :=
      (hasFDerivAt_id u).prodMk (hasFDerivAt_const _ _)
    exact ((hF.differentiable (by simp) _).hasFDerivAt.comp u h).const_smul (g t)

theorem smooth_integral (hK : IsCompact K) (hg : IntegrableOn g K μ)
    (ha : Continuous a) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun u => ∫ t in K, g t • F (u,a t) ∂μ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (integral_partial hK hg ha hF x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (integral_partial hK hg ha hF x).differentiableAt, by simp, ?_⟩
    have he := funext (fun x => (integral_partial hK hg ha hF x).fderiv)
    rw [he]
    exact ih ((contDiff_infty_iff_fderiv.mp hF).2.clm_comp contDiff_const)

end Parametric

def unitVec (t φ : ℝ) : Space :=
  !₂[t, Real.sqrt (1-t^2) * Real.cos φ, Real.sqrt (1-t^2) * Real.sin φ]

theorem unitVec_cont : Continuous (Function.uncurry unitVec) := by
  unfold Function.uncurry unitVec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem unitVec_norm {t : ℝ} (ht : t ∈ (Icc (-1 : ℝ) 1)) (φ : ℝ) : ‖unitVec t φ‖ = 1 := by
  have h : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  have eq : ‖unitVec t φ‖ ^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [unitVec,Fin.sum_univ_succ,mul_pow,Real.sq_sqrt h]
    nlinarith [congrArg (fun x => (1-t^2)*x) (Real.sin_sq_add_cos_sq φ)]
  nlinarith [norm_nonneg (unitVec t φ)]

def sphereAvg (f : Space → ℂ) (r : ℝ) : ℂ :=
  (4 * Real.pi)⁻¹ • sphereInt (fun t φ => f (r • unitVec t φ))

def radialPart (f : Space → ℂ) (x : Space) : ℂ := sphereAvg f ‖x‖

def angPart (f : Space → ℂ) (x : Space) : ℂ := f x - radialPart f x

theorem sphereAvg_even (f : Space → ℂ) : Function.Even (sphereAvg f) := by
  intro r
  unfold sphereAvg sphereInt
  congr 1
  have hl (g : ℝ → ℂ) : (∫ t in (Icc (-1 : ℝ) 1), g (-t)) = ∫ t in (Icc (-1 : ℝ) 1), g t := by
    simpa only [neg_neg,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc] using (intervalIntegral.integral_comp_neg
        (a := (-1:ℝ)) (b := 1) g)
  rw [← hl (fun t => ∫ φ in (Icc (-Real.pi) Real.pi), f (r • unitVec t φ))]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  let g := fun φ => f (r • unitVec (-t) φ)
  have hper : Function.Periodic g (2*Real.pi) := by
    intro φ
    simp [g, unitVec]
  have hneg (φ) : f (-r • unitVec t φ) = g (φ + Real.pi) := by
    have hv : unitVec (-t) (φ + Real.pi) = -unitVec t φ := by
      ext i
      fin_cases i <;> simp [unitVec]
    simp [g,hv]
  simp_rw [hneg]
  have hp := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi+2*Real.pi = Real.pi by ring] at hp
  have he := intervalIntegral.integral_comp_add_right
    (a := -Real.pi) (b := Real.pi) g Real.pi
  rw [neg_add_cancel,← two_mul,hp] at he
  simpa only [intervalIntegral.integral_of_le lng_lt.le, ← integral_Icc_eq_integral_Ioc] using he

theorem sphereAvg_compact {f : Space → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (sphereAvg f) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hc.isCompact.isBounded
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) ?_
  intro r hr
  have hz : sphereInt (fun t φ => f (r • unitVec t φ)) = 0 := by
    unfold sphereInt
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro φ _
    refine image_eq_zero_of_notMem_tsupport fun hm => hr ?_
    simpa only [Metric.mem_closedBall, dist_zero_right,norm_smul, unitVec_norm ht, mul_one]
      using hR hm
  rw [sphereAvg,hz,smul_zero]

def rayTest {β : ℝ} (hβ : 0 < β) (p : ℝ → ℂ)
    (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) : RadialTestComplex :=
  ⟨fun r => (r * Real.sqrt (β + r^2)) • p r,
    (contDiff_id.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt
      (by intro r; change β + r^2 ≠ 0; positivity))).smul hp,
    hc.smul_left (f := fun r : ℝ => r * Real.sqrt (β+r^2)), by simp⟩

private lemma angle_compact : IsCompact ((Icc (-1 : ℝ) 1) ×ˢ (Icc (-Real.pi) Real.pi)) := isCompact_Icc.prod isCompact_Icc

theorem sphereInt_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
    (hF : Continuous (Function.uncurry F)) :
    sphereInt F = ∫ z in (Icc (-1 : ℝ) 1) ×ˢ (Icc (-Real.pi) Real.pi), Function.uncurry F z := by
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (hF.continuousOn.integrableOn_compact angle_compact)]
  rfl

theorem sphereAvg_smooth {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sphereAvg f) := by
  let F := fun p : ℝ × Space => f (p.1 • p.2)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_fst.smul contDiff_snd)
  have h := smooth_integral angle_compact (μ := volume)
    (g := fun _ => (1:ℂ)) (continuous_const.continuousOn.integrableOn_compact angle_compact)
    unitVec_cont hF
  simp only [one_smul] at h
  have he : sphereAvg f = (4 * Real.pi)⁻¹ •
      (fun r => ∫ z in (Icc (-1 : ℝ) 1) ×ˢ (Icc (-Real.pi) Real.pi), F (r,Function.uncurry unitVec z)) := by
    funext r
    unfold sphereAvg
    rw [sphereInt_eq (F := fun t φ => f (r • unitVec t φ)) (hf.continuous.comp (unitVec_cont.const_smul r))]
    rfl
  rw [he]
  exact h.const_smul ((4 * Real.pi)⁻¹)

def radialTransform {β : ℝ} (hβ : 0 < β) {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : RadialTestComplex :=
  rayTest hβ (sphereAvg f) (sphereAvg_smooth hf) (sphereAvg_compact hc)

def rayKinetic (β : ℝ) (p : ℝ → ℂ) (r : ℝ) : ℝ :=
  (β + r^2)*‖deriv p r‖^2 + 2*r*⟪p r,deriv p r⟫_ℝ

def rayEnergy (Z β : ℝ) (S : ℝ → ℝ) (ell : ℕ) (τ : ℝ) (p : ℝ → ℂ) (r : ℝ) : ℝ :=
  1/2 * (r^2 * rayKinetic β p r) - Z*β*(r*‖p r‖^2) +
    r^2*(S r*‖p r‖^2) - τ*(r^2*‖p r‖^2) + ell*((ell:ℝ)+1)/2*(β+r^2)*‖p r‖^2

private def rayBoundary (β : ℝ) (p : ℝ → ℂ) (r : ℝ) := r*(β+r^2)/2 * ‖p r‖^2

private lemma rayBoundary_deriv {β : ℝ} (hβ : 0 < β) (Z : ℝ) (S : ℝ → ℝ)
    (ell : ℕ) (τ : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rayBoundary β p)
      (radialDensity Z β S ell τ (rayTest hβ p hp hc).val r -
        rayEnergy Z β S ell τ p r) r := by
  have ha : 0 < β + r^2 := by positivity
  have hs := Real.sqrt_pos.mpr ha
  have hi := hasDerivAt_id' r
  have hd := (hp.differentiable (by simp) r).hasDerivAt
  have ha' := (hi.pow 2).const_add β
  have hu : HasDerivAt (rayTest hβ p hp hc).val
      (((β+r^2+r^2)/Real.sqrt (β+r^2)) • p r +
       (r*Real.sqrt (β+r^2)) • deriv p r) r := by
    convert! (hi.mul (ha'.sqrt ha.ne')).smul hd using 1
    rw [add_comm]
    congr 2
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    nlinarith [Real.sq_sqrt ha.le]
  have hb := ((hi.mul ha').div_const 2).mul hd.norm_sq
  convert! hb using 1
  rw [radialDensity,hu.deriv,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right]
  change _ + radialPotential _ _ _ _ _ _ * ‖(r * Real.sqrt (β+r^2)) • p r‖^2 - _ = _
  have he : (β+r^2+r^2)/Real.sqrt (β+r^2) *
      ((r*Real.sqrt (β+r^2)) * ⟪p r,deriv p r⟫_ℝ) = (β+r^2+r^2)*r*⟪p r,deriv p r⟫_ℝ := by
    field_simp
  rw [he]
  simp only [radialPotential,rayEnergy,rayKinetic,norm_smul,Real.norm_eq_abs,
    sq_abs,mul_pow,div_pow,Real.sq_sqrt ha.le,Pi.mul_apply,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one]
  field_simp
  ring

theorem rayEnergy_integrable (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    (ell : ℕ) (τ : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    Integrable (rayEnergy Z β S ell τ p) := by
  have hd : Continuous (deriv p) := hp.continuous_deriv (by simp)
  have h := hp.continuous
  apply Continuous.integrable_of_hasCompactSupport
  · unfold rayEnergy rayKinetic
    fun_prop
  refine HasCompactSupport.intro (hc.isCompact.union hc.deriv.isCompact) ?_
  intro x hx
  rw [mem_union,not_or] at hx
  simp [rayEnergy, rayKinetic, image_eq_zero_of_notMem_tsupport hx.1,
    image_eq_zero_of_notMem_tsupport hx.2]

theorem radialForm_eq_rayEnergy {β : ℝ} (hβ : 0 < β) (Z : ℝ) {S : ℝ → ℝ}
    (hS : Continuous S) (ell : ℕ) (τ : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) :
    radialFormComplex Z β S ell τ (rayTest hβ p hp hc) =
      ∫ r in Ioi (0 : ℝ), rayEnergy Z β S ell τ p r := by
  have h0 : Continuous (rayBoundary β p) := by
    unfold rayBoundary
    have := hp.continuous
    fun_prop
  have ht : Tendsto (rayBoundary β p) atTop (𝓝 0) := by
    obtain ⟨R,hR⟩ := hc.isCompact.bddAbove
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with x hx
    simp [rayBoundary,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport p from
      fun hm => hx.not_ge (hR hm))]
  have hd := radialDensity_integrableOn (Z := Z) (ell := ell) (τ := τ) hβ hS
    (rayTest hβ p hp hc)
  have he := (rayEnergy_integrable Z β hS ell τ hp hc).integrableOn (s := Ioi 0)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (f' := fun r => radialDensity Z β S ell τ (rayTest hβ p hp hc).val r - rayEnergy Z β S ell τ p r)
    h0.continuousWithinAt
    (fun _ hr => rayBoundary_deriv hβ Z S ell τ hp hc hr) (hd.sub he) ht
  rw [integral_sub hd he, show rayBoundary β p 0 = 0 by simp [rayBoundary], sub_zero] at h
  exact sub_eq_zero.mp h

private theorem integrate_radial (h : ℝ → ℝ) :
    (∫ x : Space, h ‖x‖) = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * h r := by
  have e := integral_fun_norm_addHaar (volume : Measure Space) h
  norm_num [Space, Measure.real, smul_eq_mul, ENNReal.toReal_ofReal
    (show 0 ≤ Real.pi * 4 / 3 by positivity)] at e
  rw [e]
  ring

private theorem line_radial {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    {x : Space} (hx : x ≠ 0) (i : Fin 3) :
    lineDeriv ℝ (fun y : Space => p ‖y‖) x (spaceDirections i) =
      (x i / ‖x‖) • deriv p ‖x‖ := by
  have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)).hasLineDerivAt
    (spaceDirections i)
  have hnorm : HasLineDerivAt ℝ (fun y : Space => ‖y‖) (x i / ‖x‖) x (spaceDirections i) := by
    simpa [Real.sqrt_sq (norm_nonneg _),spaceDirections,EuclideanSpace.inner_single_right,
      div_eq_mul_inv, mul_assoc, mul_comm,mul_left_comm] using hd
  simpa only [zero_smul,add_zero] using! ((hp.differentiable (by simp) _).hasDerivAt.scomp (0 : ℝ) hnorm).deriv

private theorem rayKinetic_regular (β : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) :
    Continuous (rayKinetic β p) ∧ HasCompactSupport (rayKinetic β p) := by
  have h := hp.continuous
  have hd := hp.continuous_deriv (by simp)
  refine ⟨by unfold rayKinetic; fun_prop, HasCompactSupport.intro hc.deriv.isCompact ?_⟩
  intro r hr
  simp [rayKinetic,image_eq_zero_of_notMem_tsupport hr]

private theorem radial_kinetic (β : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) :
    (∑ i, ∫ x : Space, betaKinetic β x i (p ‖x‖)
      (lineDeriv ℝ (fun y : Space => p ‖y‖) x (spaceDirections i))) =
      4 * Real.pi * ∫ r in Ioi (0 : ℝ), r^2 * rayKinetic β p r := by
  let w (i : Fin 3) (x : Space) := (x i / ‖x‖)^2
  have hw {x : Space} (hx : x ≠ 0) : (∑ i, w i x) = 1 := by
    simp only [w, div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
    exact div_self (by positivity)
  obtain ⟨h,hc'⟩ := rayKinetic_regular β hp hc
  have hi : Integrable fun x : Space => rayKinetic β p ‖x‖ := by
    rw [integrable_fun_norm_addHaar]
    apply Integrable.integrableOn
    exact (continuous_id.pow _ |>.smul h).integrable_of_hasCompactSupport (hc'.smul_left (f := fun r : ℝ => r ^ (Module.finrank ℝ Space - 1)))
  have hx0 : ∀ᵐ x : Space, x ≠ 0 := by rw [ae_iff]; simp
  have hi' (i) : Integrable fun x : Space => w i x * rayKinetic β p ‖x‖ := by
    refine hi.norm.mono' ((show Measurable (w i) by unfold w; fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
    filter_upwards [hx0] with x hx
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ w i x from sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((Finset.single_le_sum
      (f := fun j => w j x) (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (hw hx))
  calc
    _ = ∑ i, ∫ x : Space, w i x * rayKinetic β p ‖x‖ := by
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
      filter_upwards [hx0] with x hx
      have H (u v : ℂ) : (⟪u,v⟫_ℂ).re = ⟪u,v⟫_ℝ := (real_inner_eq_re_inner ℂ u v).symm
      rw [line_radial hp hx,betaKinetic,H,real_inner_smul_right]
      simp only [rayKinetic,w,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      field_simp
    _ = ∫ x : Space, rayKinetic β p ‖x‖ := by
      rw [← integral_finsetSum _ (fun i _ => hi' i)]
      apply integral_congr_ae
      filter_upwards [hx0] with x hx
      rw [← Finset.sum_mul,hw hx,one_mul]
    _ = _ := integrate_radial _

theorem radial_identity_profile {β : ℝ} (hβ : 0 < β) (Z : ℝ) {S : ℝ → ℝ}
    (hS : Continuous S) (τ : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) :
    4 * Real.pi * radialFormComplex Z β S 0 τ (rayTest hβ p hp hc) =
      qBetaScreened Z β S (fun x => p ‖x‖) - τ * ∫ x : Space, ‖p ‖x‖‖^2 := by
  have hn : HasCompactSupport (fun r => ‖p r‖^2) :=
    hc.comp_left (g := fun z => ‖z‖^2) (by simp)
  have h := hp.continuous
  have hi (w : ℝ → ℝ) (hw : Continuous w) :
      IntegrableOn (fun r => w r * ‖p r‖^2) (Ioi 0) :=
    (Continuous.integrable_of_hasCompactSupport (hw.mul (h.norm.pow 2)) (hn.mul_left (f := w))).integrableOn
  have hm := hi (fun r => r^2) (by fun_prop)
  have hv := hi (fun r => r) continuous_id
  have hs : IntegrableOn (fun r => r^2 * (S r * ‖p r‖^2)) (Ioi 0) := by
    simp only [← mul_assoc]
    exact hi (fun r => r^2 * S r) (by fun_prop)
  obtain ⟨hk,hk'⟩ := rayKinetic_regular β hp hc
  have hiK : IntegrableOn (fun r => r^2 * rayKinetic β p r) (Ioi 0) :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (show HasCompactSupport (fun r => r^2 * rayKinetic β p r) from hk'.mul_left (f := fun r : ℝ => r^2))).integrableOn
  have he : (∫ r in Ioi (0 : ℝ), r^2 * (‖p r‖^2 / r)) =
      ∫ r in Ioi (0 : ℝ), r * ‖p r‖^2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    field_simp
  rw [radialForm_eq_rayEnergy hβ Z hS,qBetaScreened,qBeta,radial_kinetic β hp hc,
    integrate_radial (fun r => ‖p r‖^2 / r),he,
    integrate_radial (fun r => S r * ‖p r‖^2), integrate_radial (fun r => ‖p r‖^2)]
  simp only [rayEnergy,Nat.cast_zero,zero_mul,zero_div,add_zero]
  have iK := hiK.const_mul (1/2 : ℝ)
  have iV := hv.const_mul (Z*β)
  have e := integral_sub ((iK.sub iV).add hs) (hm.const_mul τ)
  simp only [Pi.add_apply] at e
  rw [integral_add (iK.sub iV) hs] at e
  simp only [Pi.sub_apply] at e
  rw [integral_sub iK iV] at e
  rw [e]
  simp only [integral_const_mul]
  ring

theorem radial_identity {β : ℝ} (hβ : 0 < β) (Z : ℝ) {S : ℝ → ℝ}
    (hS : Continuous S) (τ : ℝ) {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    4 * Real.pi * radialFormComplex Z β S 0 τ (radialTransform hβ hf hc) =
      qBetaScreened Z β S (radialPart f) - τ * ∫ x, ‖radialPart f x‖^2 :=
  radial_identity_profile hβ Z hS τ (sphereAvg_smooth hf) (sphereAvg_compact hc)

section Coordinates
abbrev Triple := ℝ × ℝ × ℝ
private def tripleLin : Triple ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun p := (p 0,p 1,p 2)
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  left_inv _ := rfl
  right_inv p := by ext i; fin_cases i <;> rfl

private def axis : Space ≃ᵐ Triple :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma axis_mp : MeasurePreserving axis :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

private def coords (p : Triple) : Triple :=
  (p.1*p.2.1, polarCoord.symm (p.1 * Real.sqrt (1-p.2.1^2),p.2.2))

private lemma coords_axis (r t φ : ℝ) : axis.symm (coords (r,t,φ)) = r • unitVec t φ := by
  apply axis.injective
  rw [MeasurableEquiv.apply_symm_apply]
  change coords (r,t,φ) = (r * unitVec t φ 0,r * unitVec t φ 1,r * unitVec t φ 2)
  simp [coords, polarCoord_symm_apply,unitVec,mul_assoc]

private def box : Set Triple :=
  Ioi (0:ℝ) ×ˢ (Ioo (-1:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)

private theorem coords_inj : Set.InjOn coords box := by
  rintro ⟨r,t,φ⟩ ⟨hr,ht,hφ⟩ ⟨s,u,ψ⟩ ⟨hs,hu,hψ⟩ he
  change 0 < r at hr
  change 0 < s at hs
  change t ∈ Ioo (-1:ℝ) 1 at ht
  change u ∈ Ioo (-1:ℝ) 1 at hu
  have h := congrArg (fun p => ‖axis.symm p‖) he
  simp only [coords_axis,norm_smul,unitVec_norm (Ioo_subset_Icc_self ht),
    unitVec_norm (Ioo_subset_Icc_self hu),Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg hs.le,mul_one] at h
  subst s
  have ht' := mul_left_cancel₀ hr.ne' (show r*t = r*u from congrArg Prod.fst he)
  subst u
  have ha : 0 < r*Real.sqrt (1-t^2) :=
    mul_pos hr (Real.sqrt_pos.mpr (by nlinarith [ht.1,ht.2]))
  have hφ' : (r*Real.sqrt (1-t^2),φ) ∈ polarCoord.target := by
    rw [polarCoord_target]
    exact ⟨ha,hφ⟩
  have hψ' : (r*Real.sqrt (1-t^2),ψ) ∈ polarCoord.target := by
    rw [polarCoord_target]
    exact ⟨ha,hψ⟩
  have h' := polarCoord.symm.injOn hφ' hψ' (congrArg Prod.snd he)
  rw [show φ = ψ from congrArg Prod.snd h']

private theorem coords_full : coords '' box =ᵐ[volume] (Set.univ : Set Triple) := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae polarCoord_source_ae_eq_univ]
    with p hp
  rcases p with ⟨z,y⟩
  have hy : y ∈ polarCoord.source := hp.mpr (Set.mem_univ _)
  obtain ⟨⟨s,φ⟩,hs,rfl⟩ := polarCoord.symm.surjOn hy
  rw [OpenPartialHomeomorph.symm_source,polarCoord_target] at hs
  have hs' : 0 < s := hs.1
  let r := Real.sqrt (z^2+s^2)
  have hr : 0 < r := by unfold r; positivity
  have h2 : r^2 = z^2+s^2 := Real.sq_sqrt (by positivity)
  have ha : 0 < 1-(z/r)^2 := by
    rw [div_pow,sub_pos,div_lt_one (by positivity)]
    nlinarith
  have h3 : r * Real.sqrt (1-(z/r)^2) = s := by
    apply (sq_eq_sq₀ (by positivity) hs'.le).mp
    rw [mul_pow,Real.sq_sqrt ha.le,div_pow]
    field_simp
    nlinarith
  refine iff_of_true ?_ (Set.mem_univ _)
  refine ⟨(r,z/r,φ),⟨hr,⟨by nlinarith,by nlinarith⟩,hs.2⟩,?_⟩
  simp only [coords,mul_div_cancel₀ z hr.ne',h3]

private lemma triple_det (L : Triple →L[ℝ] Triple) :
    L.det =
      (L (1,0,0)).1 * (L (0,1,0)).2.1 * (L (0,0,1)).2.2 -
      (L (1,0,0)).1 * (L (0,0,1)).2.1 * (L (0,1,0)).2.2 -
      (L (0,1,0)).1 * (L (1,0,0)).2.1 * (L (0,0,1)).2.2 +
      (L (0,1,0)).1 * (L (0,0,1)).2.1 * (L (1,0,0)).2.2 +
      (L (0,0,1)).1 * (L (1,0,0)).2.1 * (L (0,1,0)).2.2 -
      (L (0,0,1)).1 * (L (0,1,0)).2.1 * (L (1,0,0)).2.2 := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_conj L.toLinearMap tripleLin,← LinearMap.det_toMatrix',
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply]
  rfl

private theorem coords_jacobian (p : Triple) (hp : p ∈ box) :
    DifferentiableAt ℝ coords p ∧ |(fderiv ℝ coords p).det| = p.1^2 := by
  rcases p with ⟨r,t,φ⟩
  have ht : t ∈ Ioo (-1:ℝ) 1 := hp.2.1
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hs := Real.sqrt_pos.mpr ha
  have h := hasFDerivAt_id (𝕜 := ℝ) (r,t,φ)
  have hk := h.fst.mul (((h.snd.fst.pow 2).const_sub 1).sqrt ha.ne')
  have hd := (h.fst.mul h.snd.fst).prodMk ((hk.mul h.snd.snd.cos).prodMk (hk.mul h.snd.snd.sin))
  refine ⟨hd.differentiableAt, ?_⟩
  change |(fderiv ℝ (fun p : Triple => (p.1*p.2.1,
    p.1 * Real.sqrt (1-p.2.1^2) * Real.cos p.2.2,
    p.1 * Real.sqrt (1-p.2.1^2) * Real.sin p.2.2)) (r,t,φ)).det| = r^2
  erw [hd.fderiv,triple_det]
  apply (abs_eq (sq_nonneg r)).mpr
  right
  simp [ContinuousLinearMap.fst,ContinuousLinearMap.snd]
  field_simp
  linear_combination -r^2 * (Real.sin_sq_add_cos_sq φ) -
    r^2 * ((Real.sin φ)^2 + (Real.cos φ)^2) * Real.sq_sqrt ha.le

abbrev angles := Icc (-1:ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi
abbrev omegaVec := Function.uncurry unitVec

def polarPull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Space → E) (p : Triple) :=
  p.1^2 • g (p.1 • omegaVec p.2)

theorem polar_data {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space → E}
    (hg : Integrable g) :
    Integrable (polarPull g) ((volume.restrict (Ioi 0)).prod (volume.restrict angles)) ∧
    (∫ x, g x) = ∫ z, polarPull g z ∂((volume.restrict (Ioi 0)).prod (volume.restrict angles)) := by
  have : (volume : Measure Triple).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hm : MeasurableSet box :=
    measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have he : (volume.restrict (Ioi 0)).prod (volume.restrict angles) = volume.restrict box := by
    unfold box angles
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), ← Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (-1:ℝ)) (b := 1)),
      Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := -Real.pi) (b := Real.pi))]
  let f := g ∘ axis.symm
  have hf : Integrable f := axis_mp.symm.integrable_comp_of_integrable hg
  have hd (p : Triple) (hp : p ∈ box) :=
    (coords_jacobian p hp).1.hasFDerivAt.hasFDerivWithinAt (s := box)
  have hc : (fun p => |(fderiv ℝ coords p).det| • f (coords p)) =ᵐ[volume.restrict box]
      polarPull g := by
    filter_upwards [ae_restrict_mem hm] with p hp
    rw [(coords_jacobian p hp).2]
    rcases p with ⟨r,t,φ⟩
    simp only [polarPull, f, Function.comp_apply,coords_axis,omegaVec,Function.uncurry_apply_pair]
  rw [he]
  refine ⟨((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd
    coords_inj f).mp hf.integrableOn).congr hc, ?_⟩
  rw [← integral_congr_ae hc, ← integral_image_eq_integral_abs_det_fderiv_smul volume hm hd
    coords_inj f,setIntegral_congr_set coords_full,setIntegral_univ]
  exact (axis_mp.symm.integral_comp' g).symm

theorem polar_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space → E}
    (hg : Integrable g) :
    (∫ x, g x) = ∫ r in Ioi (0:ℝ), r^2 • ∫ z in angles, g (r • omegaVec z) := by
  rw [(polar_data hg).2,integral_prod _ (polar_data hg).1]
  simp only [polarPull,integral_smul]

end Coordinates

section Decomposition

abbrev Deriv3 := Space →L[ℝ] ℂ

structure Regular (f : Space → ℂ) (D : Space → Deriv3) : Prop where
  value : Continuous f
  compact : HasCompactSupport f
  derivative : Continuous D
  support : HasCompactSupport D
  line : ∀ x : Space, x ≠ 0 → ∀ i, HasLineDerivAt ℝ f (D x (spaceDirections i)) x (spaceDirections i)

variable {f g : Space → ℂ} {D F : Space → Deriv3}

theorem smooth_regular (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Regular f (fderiv ℝ f) :=
  ⟨hf.continuous,hc,hf.continuous_fderiv (by simp),hc.fderiv ℝ,
    fun x _ i => (hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _⟩

theorem Regular.sub (hf : Regular f D) (hg : Regular g F) : Regular (f - g) (D-F) :=
  ⟨hf.value.sub hg.value,hf.compact.sub hg.compact,hf.derivative.sub hg.derivative,
    hf.support.sub hg.support,fun x hx i => (hf.line x hx i).sub (hg.line x hx i)⟩

private theorem compNorm_compact {p : ℝ → ℂ} (hc : HasCompactSupport p) :
    HasCompactSupport (fun x : Space => p ‖x‖) := by
  obtain ⟨R,hR⟩ := hc.isCompact.bddAbove
  refine HasCompactSupport.intro (isCompact_closedBall 0 R) ?_
  intro x hx
  exact image_eq_zero_of_notMem_tsupport fun h =>
    hx (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hR h))

def radialGrad (p : ℝ → ℂ) (x : Space) : Deriv3 :=
  (innerSL ℝ x).smulRight (dslope (deriv p) 0 ‖x‖)

theorem radialGrad_apply {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (he : Function.Even p)
    {x : Space} (hx : x ≠ 0) (v : Space) :
    radialGrad p x v = (⟪x,v⟫_ℝ / ‖x‖) • deriv p ‖x‖ := by
  have hd := (hp.differentiable (by simp) 0).hasDerivAt
  have hz : deriv p 0 = 0 := by
    have h : HasDerivAt p ((-1:ℝ) • deriv p 0) 0 := by
      have hh := (hp.differentiable (by simp) _).hasDerivAt.scomp 0 (hasDerivAt_id' (0:ℝ)).neg
      rw [show (p ∘ (-(fun x : ℝ => x))) = p from funext he] at hh
      simpa only [Pi.neg_apply,neg_zero] using hh
    have h' := hd.unique h
    rw [neg_one_smul] at h'
    linear_combination (norm := module) (1/2:ℝ) • h'
  simp only [radialGrad,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    dslope_of_ne _ (norm_ne_zero_iff.mpr hx),slope_def_module,hz,sub_zero,
    smul_smul,div_eq_mul_inv]

theorem radial_regular {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (he : Function.Even p) : Regular (fun x : Space => p ‖x‖) (radialGrad p) := by
  have hd := (contDiff_infty_iff_deriv.mp hp).2
  have hds : Continuous (dslope (deriv p) 0) :=
    continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
      ⟨hd.continuous.continuousOn,hd.differentiable (by simp) 0⟩)
  refine ⟨hp.continuous.comp continuous_norm,compNorm_compact hc,?_,?_,?_⟩
  · unfold radialGrad
    fun_prop
  · refine HasCompactSupport.intro ((compNorm_compact hc.deriv).isCompact.insert 0) ?_
    intro x hx
    simp only [Set.mem_insert_iff,not_or] at hx
    ext v
    rw [radialGrad_apply hp he hx.1]
    have hz : deriv p ‖x‖ = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y : Space => deriv p ‖y‖) hx.2
    simp [hz]
  · intro x hx i
    rw [radialGrad_apply hp he hx]
    have hd' : DifferentiableAt ℝ (fun y : Space => p ‖y‖) x :=
      (hp.differentiable (by simp) _).comp x (differentiableAt_id.norm ℝ hx)
    have hh := hd'.hasFDerivAt.hasLineDerivAt (spaceDirections i)
    rw [← hd'.lineDeriv_eq_fderiv, line_radial hp hx] at hh
    simpa [spaceDirections,EuclideanSpace.inner_single_right] using hh

def energyDensity (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    (x : Space) (u : ℂ) (L : Deriv3) : ℝ :=
  (1/2) * (∑ i, betaKinetic β x i u (L (spaceDirections i))) - Z*β*(‖u‖^2 / ‖x‖) +
    S ‖x‖ * ‖u‖^2 - τ * ‖u‖^2

private theorem nuclear_integrable_space (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖^2 / ‖x‖) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hc.isCompact.isBounded
  let w := fun r : ℝ => if r ≤ R then r⁻¹ else 0
  have hi : Integrable (fun x : Space => w ‖x‖) := by
    rw [integrable_fun_norm_addHaar]
    norm_num [Space,smul_eq_mul]
    refine ((continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := R)).integrable_indicator
      measurableSet_Icc).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro r hr
    change 0 < r at hr
    by_cases h : r ≤ R
    · simp [indicator,w,h,hr.le]
      field_simp
    simp [indicator,w,h]
  have h : Integrable (fun x => w ‖x‖ * ‖f x‖^2) := by
    refine (hi.integrableOn.mul_continuousOn (hf.norm.pow 2).continuousOn hc.isCompact
      ).integrable_of_forall_notMem_eq_zero ?_
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  apply h.congr
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tsupport f
  · have hle : ‖x‖ ≤ R := by simpa using hR hx
    simp [w, hle, div_eq_mul_inv, mul_comm]
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem Regular.energy_integral (hg : Regular g D) (Z β : ℝ) {S : ℝ → ℝ}
    (hS : Continuous S) (τ : ℝ) :
    Integrable (fun x => energyDensity Z β S τ x (g x) (D x)) ∧
    (∫ x, energyDensity Z β S τ x (g x) (D x)) =
      qBetaScreened Z β S g - τ * ∫ x, ‖g x‖^2 := by
  have hv := hg.value
  have hd := hg.derivative
  have iK (i) : Integrable fun x => betaKinetic β x i (g x) (D x (spaceDirections i)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold betaKinetic
      fun_prop
    refine HasCompactSupport.intro hg.support.isCompact fun x hx => ?_
    simp [betaKinetic,image_eq_zero_of_notMem_tsupport hx]
  have iA : Integrable fun x => 1/2 * (∑ i, betaKinetic β x i (g x) (D x (spaceDirections i))) :=
    (integrable_finsetSum _ (fun i _ => iK i)).const_mul _
  have iV := (nuclear_integrable_space hv hg.compact).const_mul (Z*β)
  have iS : Integrable fun x => S ‖x‖ * ‖g x‖^2 := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    refine HasCompactSupport.intro hg.compact.isCompact fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  have iM := (hv.memLp_of_hasCompactSupport (μ := volume) (p := 2) hg.compact).norm.integrable_sq.const_mul τ
  refine ⟨((iA.sub iV).add iS).sub iM,?_⟩
  have e := integral_sub ((iA.sub iV).add iS) iM
  simp only [Pi.add_apply] at e
  rw [integral_add (iA.sub iV) iS] at e
  simp only [Pi.sub_apply] at e
  rw [integral_sub iA iV] at e
  unfold energyDensity qBetaScreened qBeta
  simp only [integral_const_mul] at e
  rw [e,integral_finsetSum _ (fun i _ => iK i)]
  have h0 : ∀ᵐ x : Space, x ≠ 0 := by rw [ae_iff]; simp
  have hi (i) :
      (∫ x, betaKinetic β x i (g x) (D x (spaceDirections i))) =
        ∫ x, betaKinetic β x i (g x) (lineDeriv ℝ g x (spaceDirections i)) := by
    refine integral_congr_ae (h0.mono fun x hx => ?_)
    simp only [(hg.line x hx i).lineDeriv]
  simp_rw [hi]

theorem Regular.mass_integrable (hg : Regular g D) :
    Integrable (fun x => ‖g x‖^2) :=
  (hg.value.memLp_of_hasCompactSupport hg.compact).norm.integrable_sq

private theorem sphereAvg_eq {f : Space → ℂ} (hf : Continuous f) (r : ℝ) :
    sphereAvg f r = (4*Real.pi)⁻¹ • ∫ z in angles, f (r • omegaVec z) := by
  unfold sphereAvg
  rw [sphereInt_eq (F := fun t φ => f (r • unitVec t φ)) (hf.comp (unitVec_cont.const_smul r))]
  rfl

theorem sphereAvg_deriv {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (sphereAvg f) r =
      (4*Real.pi)⁻¹ • ∫ z in angles, fderiv ℝ f (r • omegaVec z) (omegaVec z) := by
  let F := fun p : ℝ × Space => f (p.1 • p.2)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_fst.smul contDiff_snd)
  have h := integral_partial angle_compact (μ := volume)
    (g := fun _ => (1:ℂ)) (continuous_const.continuousOn.integrableOn_compact angle_compact)
    unitVec_cont hF r
  have hc : Continuous (fun z => firstPartial F (r,omegaVec z)) :=
    ((hF.continuous_fderiv (by simp)).clm_comp (continuous_const
      (y := ContinuousLinearMap.inl ℝ ℝ Space))).comp (continuous_const.prodMk unitVec_cont)
  have he (y : Space) : firstPartial F (r,y) 1 = fderiv ℝ f (r • y) y := by
    let L := fun t : ℝ => (t,y)
    have hd : HasDerivAt L (1,0) r := (hasDerivAt_id' r).prodMk (hasDerivAt_const _ _)
    have ht : HasDerivAt (fun t => t • y) y r := by simpa using (hasDerivAt_id' r).smul_const y
    exact (((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hd).unique
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r ht))
  simp only [one_smul] at h
  have h' := h.hasDerivAt
  rw [ContinuousLinearMap.integral_apply (hc.continuousOn.integrableOn_compact angle_compact)] at h'
  simp only [he] at h'
  rw [funext (sphereAvg_eq hf.continuous)]
  exact (h'.const_smul ((4*Real.pi)⁻¹)).deriv

private theorem area_eq : volume.real angles = 4 * Real.pi := by
  rw [Measure.volume_eq_prod,Measure.real,Measure.prod_prod,ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (by norm_num),max_eq_left (sub_pos.mpr lng_lt).le]
  ring

private lemma mean_deviation {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    (∫ z in angles, g z - (4*Real.pi)⁻¹ • (∫ w in angles, g w)) = 0 := by
  have hi : IntegrableOn g angles := hg.continuousOn.integrableOn_compact angle_compact
  have : IsFiniteMeasure (volume.restrict angles) := ⟨by simpa using angle_compact.measure_lt_top (μ := volume)⟩
  rw [integral_sub hi (integrable_const _),setIntegral_const,area_eq,smul_smul,
    mul_inv_cancel₀ (by positivity),one_smul,sub_self]

private theorem radialPart_ray {r : ℝ} (hr : 0 < r) (f : Space → ℂ) {z : ℝ × ℝ}
    (hz : z ∈ angles) : radialPart f (r • omegaVec z) = sphereAvg f r := by
  have hv : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  simp [radialPart,norm_smul,hv,abs_of_pos hr]

theorem angular_zero (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∫ z in angles, angPart f (r • omegaVec z)) = 0 := by
  refine Eq.trans ?_ (mean_deviation (g := fun z => f (r • omegaVec z))
    (hf.comp (unitVec_cont.const_smul r)))
  refine setIntegral_congr_fun (angle_compact.measurableSet) fun z hz => ?_
  rw [angPart,radialPart_ray hr f hz,sphereAvg_eq hf]

theorem ang_regular (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Regular (angPart f) (fderiv ℝ f - radialGrad (sphereAvg f)) :=
  (smooth_regular hf hc).sub (radial_regular (sphereAvg_smooth hf)
    (sphereAvg_compact hc) (sphereAvg_even f))

def meridian (t φ : ℝ) : Space :=
  !₂[Real.sqrt (1-t^2),-t * Real.cos φ,-t * Real.sin φ]

def parallelVec (φ : ℝ) : Space := !₂[0, -Real.sin φ, Real.cos φ]

private theorem meridian_cont : Continuous (Function.uncurry meridian) := by
  unfold Function.uncurry meridian
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem parallelVec_cont : Continuous parallelVec := by
  unfold parallelVec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem frame_orth (t : ℝ) (φ : ℝ) :
    ⟪unitVec t φ,meridian t φ⟫_ℝ = 0 ∧ ⟪unitVec t φ,parallelVec φ⟫_ℝ = 0 := by
  simp [unitVec,meridian,parallelVec,PiLp.inner_apply,Fin.sum_univ_succ]
  constructor
  · linear_combination -t * Real.sqrt (1-t^2) * Real.sin_sq_add_cos_sq φ
  · ring

private theorem rotate_energy {u v : ℝ} (he : u^2 + v^2 = 1) (x y : ℂ) :
    ‖u • x + v • y‖^2 + ‖v • x - u • y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  linear_combination (‖x‖^2 + ‖y‖^2) * he

private theorem frame_energy (L : Deriv3) {t : ℝ} (ht : t ∈ (Icc (-1 : ℝ) 1)) (φ : ℝ) :
    (∑ i, ‖L (spaceDirections i)‖^2) = ‖L (unitVec t φ)‖^2 +
      ‖L (meridian t φ)‖^2 + ‖L (parallelVec φ)‖^2 := by
  let x := spaceDirections 0
  let y := spaceDirections 1
  let z := spaceDirections 2
  let w := Real.cos φ • y + Real.sin φ • z
  let s := Real.sqrt (1-t^2)
  have ha : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  have he : t^2 + s^2 = 1 := by simp [s,Real.sq_sqrt ha]
  have hu : unitVec t φ = t • x + s • w := by
    ext j
    fin_cases j <;> simp [unitVec, x,y,z,w,s,spaceDirections]
  have hv : meridian t φ = s • x - t • w := by
    ext j
    fin_cases j <;> simp [meridian, x,y,z,w,s,spaceDirections]
  have hw : parallelVec φ = Real.cos φ • z - Real.sin φ • y := by
    ext j
    fin_cases j <;> simp [parallelVec, y,z,spaceDirections]
  rw [hu,hv,hw,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,
    map_smul,map_smul,rotate_energy he]
  have h := rotate_energy (Real.sin_sq_add_cos_sq φ) (L z) (L y)
  simp only [w,map_add,map_smul]
  rw [add_assoc,add_comm (Real.cos φ • L y), h]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [add_comm (‖L z‖^2)]
  rfl

private theorem energyDensity_eq (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    (x : Space) (u : ℂ) (L : Deriv3) :
    energyDensity Z β S τ x u L = 1/2 * ((β+‖x‖^2) * (∑ i, ‖L (spaceDirections i)‖^2) +
      2*⟪u,L x⟫_ℝ) - Z*β*(‖u‖^2/‖x‖) + S ‖x‖*‖u‖^2 - τ*‖u‖^2 := by
  have he : (∑ i, x i • spaceDirections i) = x := by
    ext j
    simp [spaceDirections,Pi.single_apply]
  have hi (y : ℂ) : (⟪u,y⟫_ℂ).re = ⟪u,y⟫_ℝ := (real_inner_eq_re_inner ℂ u y).symm
  have hh : ∑ i, x i * ⟪u,L (spaceDirections i)⟫_ℝ = ⟪u,L x⟫_ℝ := by
    simp_rw [← real_inner_smul_right, ← map_smul]
    rw [← inner_sum,← map_sum,he]
  simp only [energyDensity,betaKinetic,hi,Finset.sum_add_distrib,
    mul_assoc (2:ℝ),← Finset.mul_sum,hh]

private theorem radialGrad_ray {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (he : Function.Even p)
    {r : ℝ} (hr : 0 < r) {w : Space} (hw : ‖w‖ = 1) (v : Space) :
    radialGrad p (r • w) v = ⟪w,v⟫_ℝ • deriv p r := by
  have hn : ‖r • w‖ = r := by simp [norm_smul, hw,abs_of_pos hr]
  rw [radialGrad_apply hp he (norm_pos_iff.mp (hn.symm ▸ hr)),hn,real_inner_smul_left,
    mul_div_cancel_left₀ _ hr.ne']

private theorem radialGrad_radial {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (he : Function.Even p)
    {r : ℝ} (hr : 0 < r) {w : Space} (hw : ‖w‖ = 1) :
    radialGrad p (r • w) w = deriv p r := by
  rw [radialGrad_ray hp he hr hw,real_inner_self_eq_norm_sq,hw,one_pow,one_smul]

private def angularGrad (f : Space → ℂ) := fderiv ℝ f - radialGrad (sphereAvg f)

private theorem angularGrad_zero (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r) :
    (∫ z in angles, angularGrad f (r • omegaVec z) (omegaVec z)) = 0 := by
  have hc : Continuous (fun z => fderiv ℝ f (r • omegaVec z) (omegaVec z)) :=
    ((hf.continuous_fderiv (by simp)).comp (unitVec_cont.const_smul r)).clm_apply unitVec_cont
  refine Eq.trans ?_ (mean_deviation hc)
  refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
  have hn : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  change fderiv ℝ f (r • omegaVec z) (omegaVec z) -
    radialGrad (sphereAvg f) (r • omegaVec z) (omegaVec z) = _
  rw [radialGrad_radial (sphereAvg_smooth hf) (sphereAvg_even f) hr hn,sphereAvg_deriv hf]

private theorem energy_cross (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (t φ : ℝ) (ht : t ∈ (Icc (-1 : ℝ) 1))
    {r : ℝ} (hr : 0 < r) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (he : Function.Even p)
    (u : ℂ) (L : Deriv3) :
    let w := unitVec t φ
    let x := r • w
    let P := radialGrad p x
    energyDensity Z β S τ x (p r + u) (P+L) =
      energyDensity Z β S τ x (p r) P + energyDensity Z β S τ x u L +
      ⟪r • deriv p r + (2*(S r-τ)-2*Z*β/r) • p r,u⟫_ℝ +
      ⟪(β+r^2) • deriv p r + r • p r,L w⟫_ℝ := by
  have hw := unitVec_norm ht φ
  have hn : ‖r • unitVec t φ‖ = r := by simp [norm_smul,hw,abs_of_pos hr]
  dsimp only
  have hE (M) := frame_energy M ht φ
  simp only [energyDensity_eq,hn,hE]
  simp only [add_apply,map_smul,
    radialGrad_radial hp he hr hw]
  rw [radialGrad_ray hp he hr hw (meridian t φ),radialGrad_ray hp he hr hw (parallelVec φ),
    (frame_orth t φ).1,(frame_orth t φ).2]
  simp only [zero_smul,zero_add,norm_zero,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,real_inner_comm u (deriv p r)]
  ring

private theorem integral_cross_zero {u : ℝ × ℝ → ℂ} (hu : Continuous u)
    (hz : (∫ z in angles, u z) = 0) (c : ℂ) :
    IntegrableOn (fun z => ⟪c,u z⟫_ℝ) angles ∧ (∫ z in angles, ⟪c,u z⟫_ℝ) = 0 := by
  have hi : IntegrableOn u angles := hu.continuousOn.integrableOn_compact angle_compact
  exact ⟨(innerSL ℝ c).integrable_comp hi,by rw [integral_inner hi,hz,inner_zero_right]⟩

private theorem shifted_orthogonal (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    (τ : ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    qBetaScreened Z β S f - τ * (∫ x, ‖f x‖^2) =
      (qBetaScreened Z β S (radialPart f) - τ * (∫ x, ‖radialPart f x‖^2)) +
      (qBetaScreened Z β S (angPart f) - τ * (∫ x, ‖angPart f x‖^2)) := by
  let p := sphereAvg f
  have hp := sphereAvg_smooth hf
  have he := sphereAvg_even f
  have hP : Regular (radialPart f) (radialGrad p) :=
    radial_regular hp (sphereAvg_compact hc) he
  have hA := ang_regular hf hc
  obtain ⟨iF,eF⟩ := (smooth_regular hf hc).energy_integral Z β hS τ
  obtain ⟨iA,eA⟩ := hA.energy_integral Z β hS τ
  obtain ⟨iP,eP⟩ := hP.energy_integral Z β hS τ
  rw [← eF,← eP,← eA,← sub_eq_zero, ← integral_add iP iA]
  have es := integral_sub iF (iP.add iA)
  simp only [Pi.add_apply] at es
  rw [← es]
  have ep := polar_integral (iF.sub' (iP.add iA))
  simp only [Pi.add_apply] at ep
  rw [ep]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  suffices hx : (∫ z in angles,
      energyDensity Z β S τ (r • omegaVec z) (f (r • omegaVec z)) (fderiv ℝ f (r • omegaVec z)) -
      (energyDensity Z β S τ (r • omegaVec z) (radialPart f (r • omegaVec z))
        (radialGrad p (r • omegaVec z)) +
      energyDensity Z β S τ (r • omegaVec z) (angPart f (r • omegaVec z))
        (angularGrad f (r • omegaVec z)))) = 0 by
    exact (congrArg ((r^2) • ·) hx).trans (smul_zero _)
  obtain ⟨h1,e1⟩ := integral_cross_zero (hA.value.comp (unitVec_cont.const_smul r))
    (angular_zero hf.continuous hr) (r • deriv p r + (2*(S r-τ)-2*Z*β/r) • p r)
  obtain ⟨h2,e2⟩ := integral_cross_zero
    ((hA.derivative.comp (unitVec_cont.const_smul r)).clm_apply unitVec_cont)
    (angularGrad_zero hf hr) ((β+r^2) • deriv p r + r • p r)
  refine Eq.trans ?_ ((integral_add h1 h2).trans (by rw [e1,e2,add_zero]))
  refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
  rcases z with ⟨t,φ⟩
  have H := energy_cross Z β S τ t φ hz.1 hr hp he (angPart f (r • unitVec t φ))
    (angularGrad f (r • unitVec t φ))
  have hval := radialPart_ray hr f hz
  have ev : sphereAvg f r + angPart f (r • unitVec t φ) = f (r • unitVec t φ) := by
    change sphereAvg f r + (f _ - radialPart f (r • omegaVec (t,φ))) = _
    rw [hval,add_sub_cancel]
  have eD : radialGrad (sphereAvg f) (r • unitVec t φ) +
      angularGrad f (r • unitVec t φ) = fderiv ℝ f (r • unitVec t φ) :=
    add_sub_cancel ..
  dsimp only at H
  rw [ev,eD] at H
  rw [hval]
  exact sub_eq_iff_eq_add.mpr (H.trans ((add_assoc ..).trans (add_comm ..)))

theorem qBetaScreened_orthogonal (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    qBetaScreened Z β S f = qBetaScreened Z β S (radialPart f) +
      qBetaScreened Z β S (angPart f) := by
  simpa using shifted_orthogonal Z β hS 0 hf hc

theorem mass_orthogonal (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖f x‖^2) = (∫ x, ‖radialPart f x‖^2) + ∫ x, ‖angPart f x‖^2 := by
  have h : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have H := shifted_orthogonal 0 1 h 1 hf hc
  rw [qBetaScreened_orthogonal 0 1 h hf hc] at H
  linarith

private lemma vec_deriv {x y z : ℝ → ℝ} {a b c t : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) (hz : HasDerivAt z c t) :
    HasDerivAt (fun s => (!₂[x s, y s, z s] : Space)) (!₂[a,b,c] : Space) t := by
  have h : HasDerivAt (fun s => ![x s,y s,z s]) ![a,b,c] t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t h

private lemma unitVec_dlat {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun u => unitVec u φ) ((Real.sqrt (1-t^2))⁻¹ • meridian t φ) t := by
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hs := Real.sqrt_pos.mpr ha
  have h := (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt ha.ne'
  convert! vec_deriv (hasDerivAt_id' t) (h.mul_const (Real.cos φ)) (h.mul_const (Real.sin φ)) using 1
  ext i
  fin_cases i <;> simp [meridian] <;> field_simp

private lemma unitVec_dlng (t φ : ℝ) :
    HasDerivAt (unitVec t) (Real.sqrt (1-t^2) • parallelVec φ) φ := by
  convert! vec_deriv (hasDerivAt_const φ t)
    ((Real.hasDerivAt_cos φ).const_mul (Real.sqrt (1-t^2)))
    ((Real.hasDerivAt_sin φ).const_mul (Real.sqrt (1-t^2))) using 1
  ext i
  fin_cases i <;> simp [parallelVec]

private theorem t_poincare (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    let W := fun z => f (r • omegaVec z) - sphereAvg f r
    let D := fun z => fderiv ℝ f (r • omegaVec z)
    2 * (∫ z in angles, ‖W z‖^2) ≤
      (∫ z in angles, ‖r • D z (meridian z.1 z.2)‖^2) +
      ∫ z in angles, ‖r • D z (parallelVec z.2)‖^2 := by
  let F := fun t φ => f (r • unitVec t φ) - sphereAvg f r
  let B := fun t φ => r • fderiv ℝ f (r • unitVec t φ) (meridian t φ)
  let C := fun t φ => r • fderiv ℝ f (r • unitVec t φ) (parallelVec φ)
  have hF : Continuous (Function.uncurry F) :=
    (hf.continuous.comp (unitVec_cont.const_smul r)).sub continuous_const
  have hm := meridian_cont
  have hp := parallelVec_cont
  have hD := (hf.continuous_fderiv (by simp)).comp (unitVec_cont.const_smul r)
  have hB : Continuous (Function.uncurry B) := (hD.clm_apply hm).const_smul r
  have hC : Continuous (Function.uncurry C) := (hD.clm_apply (hp.comp continuous_snd)).const_smul r
  have hz : sphereInt F = 0 := by
    rw [sphereInt_eq hF]
    simp only [Function.uncurry,F,sphereAvg_eq hf.continuous]
    exact mean_deviation (hf.continuous.comp (unitVec_cont.const_smul r))
  have hper (t : ℝ) (_ : t ∈ (Icc (-1 : ℝ) 1)) : F t Real.pi = F t (-Real.pi) := by
    simp [F,unitVec]
  have ht (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (φ : ℝ) :
      HasDerivAt (fun u => F u φ) ((Real.sqrt (1-t^2))⁻¹ • B t φ) t := by
    have h := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((unitVec_dlat ht φ).const_smul r)).sub_const (sphereAvg f r)
    simpa only [F,B,Function.comp_apply,Pi.smul_apply,map_smul,smul_comm r (Real.sqrt _)⁻¹] using! h
  have hφ (t : ℝ) (_ : t ∈ (Icc (-1 : ℝ) 1)) (φ : ℝ) :
      HasDerivAt (F t) (Real.sqrt (1-t^2) • C t φ) φ := by
    have h := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt φ
      ((unitVec_dlng t φ).const_smul r)).sub_const (sphereAvg f r)
    simpa only [F,C,Function.comp_apply,Pi.smul_apply,map_smul,smul_comm r (Real.sqrt _)] using! h
  have h := sphere_poincare hF hB hC hz hper ht hφ
  rw [sphereInt_eq (F := fun t φ => ‖F t φ‖^2) (by exact hF.norm.pow 2),
    sphereInt_eq (F := fun t φ => ‖B t φ‖^2) (by exact hB.norm.pow 2),
    sphereInt_eq (F := fun t φ => ‖C t φ‖^2) (by exact hC.norm.pow 2)] at h
  exact h

private def angularRay (f : Space → ℂ) (z : ℝ × ℝ) (r : ℝ) :=
  f (r • omegaVec z) - sphereAvg f r

private lemma angularRay_smooth (hf : ContDiff ℝ ∞ f) (z : ℝ × ℝ) :
    ContDiff ℝ ∞ (angularRay f z) :=
  (hf.comp (contDiff_id.smul contDiff_const)).sub (sphereAvg_smooth hf)

private lemma angularRay_bound (hc : HasCompactSupport f) :
    ∃ R : ℝ, ∀ z ∈ angles, ∀ r, R < |r| → angularRay f z r = 0 := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hc.isCompact.isBounded
  obtain ⟨S,hS⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (sphereAvg_compact hc).isCompact.isBounded
  refine ⟨max R S,fun z hz r hr => ?_⟩
  have hv : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  have h1 : r • omegaVec z ∉ tsupport f := by
    intro h
    exact (lt_of_le_of_lt (le_max_left _ _) hr).not_ge (by simpa [norm_smul,hv] using hR h)
  have h2 : r ∉ tsupport (sphereAvg f) := by
    intro h
    exact (lt_of_le_of_lt (le_max_right _ _) hr).not_ge (by simpa using hS h)
  simp [angularRay, image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2]

private lemma angularRay_deriv (hf : ContDiff ℝ ∞ f) (z : ℝ × ℝ) (r : ℝ) :
    deriv (angularRay f z) r =
      fderiv ℝ f (r • omegaVec z) (omegaVec z) - deriv (sphereAvg f) r := by
  have hd : HasDerivAt (fun s : ℝ => s • omegaVec z) (omegaVec z) r := by
    simpa using (hasDerivAt_id' r).smul_const (omegaVec z)
  exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hd).sub
    (((sphereAvg_smooth hf).differentiable (by simp) r).hasDerivAt)).deriv

private def channel (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ) (p : Triple) :=
  rayEnergy Z β S 1 τ (angularRay f p.2) p.1

private lemma channel_integrable (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (channel Z β S τ f) ((volume.restrict (Ioi 0)).prod (volume.restrict angles)) := by
  have hg : Continuous (channel Z β S τ f) := by
    have h := hf.continuous
    have hd := hf.continuous_fderiv (by simp)
    have ha := (sphereAvg_smooth hf).continuous
    have hb := (sphereAvg_smooth hf).continuous_deriv (by simp)
    have hw : Continuous omegaVec := unitVec_cont
    change Continuous (fun p => channel Z β S τ f p)
    simp only [channel,rayEnergy,rayKinetic,angularRay_deriv hf,angularRay]
    fun_prop
  obtain ⟨R,hR⟩ := angularRay_bound hc
  rw [Measure.prod_restrict]
  let K := Icc (-R) R ×ˢ angles
  have hK : IsCompact K := isCompact_Icc.prod angle_compact
  have hi : IntegrableOn (channel Z β S τ f) K (volume.prod volume) :=
    hg.continuousOn.integrableOn_compact hK
  refine hi.integrable_indicator hK.measurableSet |>.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod angle_compact.measurableSet)] with p hp
  by_cases h : p ∈ K
  · exact indicator_of_mem h _
  have hl : R < |p.1| := not_le.mp (fun hn => h ⟨abs_le.mp hn,hp.2⟩)
  have he : angularRay f p.2 =ᶠ[𝓝 p.1] fun _ => 0 :=
    ((continuous_abs.tendsto p.1).eventually (eventually_gt_nhds hl)).mono fun r hr =>
      hR p.2 hp.2 r hr
  simp [indicator_of_notMem h,channel,rayEnergy,rayKinetic,he.eq_of_nhds,he.deriv_eq]

private def angularDensity (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ) (x : Space) :=
  energyDensity Z β S τ x (angPart f x) (angularGrad f x)

private lemma density_algebra {r : ℝ} (hr : 0 < r) (Z β S τ a b c d k : ℝ) :
    r^2 * (1/2*((β+r^2)*(b+c+d) + 2*(r*k)) - Z*β*(a/r) + S*a - τ*a) =
      1/2*(r^2*((β+r^2)*b + 2*r*k)) - Z*β*(r*a) + r^2*(S*a) - τ*(r^2*a) +
      1*(1+1)/2*(β+r^2)*a + (β+r^2)/2 * (r^2*c+r^2*d-2*a) := by
  field_simp
  ring

private theorem density_in_frame (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    {t r : ℝ} (hr : 0 < r) (ht : t ∈ (Icc (-1 : ℝ) 1)) (φ : ℝ) (p : ℝ → ℂ) (L : Deriv3)
    (hd : L (unitVec t φ) = deriv p r) :
    r^2 * energyDensity Z β S τ (r • unitVec t φ) (p r) L =
      rayEnergy Z β S 1 τ p r +
      ((β+r^2)/2) * ((‖r • L (meridian t φ)‖^2 + ‖r • L (parallelVec φ)‖^2) -
        2*‖p r‖^2) := by
  have hn : ‖r • unitVec t φ‖ = r := by simp [norm_smul,unitVec_norm ht,abs_of_pos hr]
  rw [energyDensity_eq,hn,frame_energy L ht φ,map_smul,hd,real_inner_smul_right]
  simp only [rayEnergy,rayKinetic,Nat.cast_one,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact density_algebra hr Z β (S r) τ _ _ _ _ _

private theorem angularDensity_pointwise (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ} (hz : z ∈ angles) :
    let D := fderiv ℝ f (r • omegaVec z)
    polarPull (angularDensity Z β S τ f) (r,z) = channel Z β S τ f (r,z) +
      ((β+r^2)/2) * ((‖r • D (meridian z.1 z.2)‖^2 + ‖r • D (parallelVec z.2)‖^2) -
        2*‖angularRay f z r‖^2) := by
  let w := omegaVec z
  have hw : ‖w‖ = 1 := unitVec_norm hz.1 _
  have hp := sphereAvg_smooth hf
  have he := sphereAvg_even f
  have hv : angPart f (r • w) = angularRay f z r := by
    unfold angPart w
    rw [radialPart_ray hr f hz]
    rfl
  have hd : angularGrad f (r • w) w = deriv (angularRay f z) r := by
    rw [angularRay_deriv hf,angularGrad,Pi.sub_apply,sub_apply,radialGrad_radial hp he hr hw]
  have hT (v : Space) (h : ⟪w,v⟫_ℝ = 0) :
      angularGrad f (r • w) v = fderiv ℝ f (r • w) v := by
    rw [angularGrad,Pi.sub_apply,sub_apply,radialGrad_ray hp he hr hw,h,zero_smul,sub_zero]
  have H := density_in_frame Z β S τ hr hz.1 z.2 (angularRay f z) (angularGrad f (r • w)) hd
  rw [hT _ (frame_orth _ _).1, hT _ (frame_orth _ _).2] at H
  change r^2 * energyDensity Z β S τ (r • w) (angPart f (r • w)) (angularGrad f (r • w)) = _
  rw [hv]
  exact H
/-- The centrifugal contribution in the first nonconstant channel is paid for
by the two tangent derivatives, after integration at fixed radius. -/
theorem angular_lower {Z β : ℝ} (hβ : 0 < β) {S : ℝ → ℝ} (hS : Continuous S)
    {τ : ℝ} (h₁ : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 1 τ u)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    τ * (∫ x, ‖angPart f x‖^2) ≤ qBetaScreened Z β S (angPart f) := by
  let C := channel Z β S τ f
  obtain ⟨hI,he⟩ := (ang_regular hf hc).energy_integral Z β hS τ
  rw [← sub_nonneg, ← he, (polar_data hI).2]
  have hi := (polar_data hI).1
  have hC := channel_integrable Z β hS τ hf hc
  refine le_trans (b := ∫ p, C p ∂((volume.restrict (Ioi 0)).prod (volume.restrict angles))) ?_ ?_
  · rw [integral_prod_symm _ hC]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem angle_compact.measurableSet] with z hz
    have hcc : HasCompactSupport (angularRay f z) := by
      obtain ⟨R,hR⟩ := angularRay_bound hc
      refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) R) ?_
      intro r hr
      exact hR z hz r (not_le.mp fun h => hr (by simpa using h))
    have h := h₁ (rayTest hβ (angularRay f z) (angularRay_smooth hf z) hcc)
    rw [radialForm_eq_rayEnergy hβ Z hS] at h
    exact h
  rw [integral_prod _ hC,integral_prod _ hi]
  refine integral_mono_ae hC.integral_prod_left hi.integral_prod_left ?_
  filter_upwards [hC.prod_right_ae,ae_restrict_mem measurableSet_Ioi] with r hrC hr
  change 0 < r at hr
  let D := fun z => fderiv ℝ f (r • omegaVec z)
  let M := fun z : ℝ × ℝ => ‖r • D z (meridian z.1 z.2)‖^2
  let P := fun z : ℝ × ℝ => ‖r • D z (parallelVec z.2)‖^2
  let W := fun z => ‖angularRay f z r‖^2
  have hm := meridian_cont
  have hp := parallelVec_cont
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).comp (unitVec_cont.const_smul r)
  have iM : IntegrableOn M angles := (((hD.clm_apply hm).const_smul r).norm.pow 2).continuousOn.integrableOn_compact angle_compact
  have iP : IntegrableOn P angles := (((hD.clm_apply (hp.comp continuous_snd)).const_smul r).norm.pow 2).continuousOn.integrableOn_compact angle_compact
  have iW : IntegrableOn W angles := (((hf.continuous.comp (unitVec_cont.const_smul r)).sub
    continuous_const).norm.pow 2).continuousOn.integrableOn_compact angle_compact
  let V := fun z => (β+r^2)/2 * (M z + P z - 2 * W z)
  have iV : IntegrableOn V angles := ((iM.add iP).sub (iW.const_mul 2)).const_mul _
  have hn : 0 ≤ ∫ z in angles, V z := by
    have e := integral_sub (iM.add iP) (iW.const_mul 2)
    simp only [Pi.add_apply] at e
    unfold V
    rw [integral_const_mul,e,integral_add iM iP,integral_const_mul]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (t_poincare hf r))
  have h := (le_add_of_nonneg_right (a := ∫ z in angles, C (r,z)) hn).trans_eq
    (integral_add hrC iV).symm
  exact h.trans_eq (setIntegral_congr_fun angle_compact.measurableSet fun z hz =>
    (angularDensity_pointwise Z β S τ hf hr hz).symm)

end Decomposition
end Angular

export Angular (sphereAvg angPart sphereAvg_even sphereAvg_smooth sphereAvg_compact
  mass_orthogonal qBetaScreened_orthogonal radialTransform radial_identity sphere_poincare angular_lower)

end
end W4Ionization.Unconditional
