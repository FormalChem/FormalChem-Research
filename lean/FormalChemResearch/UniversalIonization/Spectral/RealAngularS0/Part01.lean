module

public import FormalChemResearch.UniversalIonization.Spectral.RealWeightedRemoval
public import FormalChemResearch.UniversalIonization.Spectral.RealRadialIndex

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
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

lemma lng_lt : -Real.pi < Real.pi := neg_lt_self Real.pi_pos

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

def coeff (F : ℝ → ℝ → ℂ) (m : ℤ) (t : ℝ) := fourierCoeffOn lng_lt (F t) m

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

lemma angle_compact : IsCompact ((Icc (-1 : ℝ) 1) ×ˢ (Icc (-Real.pi) Real.pi)) := isCompact_Icc.prod isCompact_Icc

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

def rayBoundary (β : ℝ) (p : ℝ → ℂ) (r : ℝ) := r*(β+r^2)/2 * ‖p r‖^2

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

theorem line_radial {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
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
def tripleLin : Triple ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun p := (p 0,p 1,p 2)
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  left_inv _ := rfl
  right_inv p := by ext i; fin_cases i <;> rfl

def axis : Space ≃ᵐ Triple :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

lemma axis_mp : MeasurePreserving axis :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

def coords (p : Triple) : Triple :=
  (p.1*p.2.1, polarCoord.symm (p.1 * Real.sqrt (1-p.2.1^2),p.2.2))

lemma coords_axis (r t φ : ℝ) : axis.symm (coords (r,t,φ)) = r • unitVec t φ := by
  apply axis.injective
  rw [MeasurableEquiv.apply_symm_apply]
  change coords (r,t,φ) = (r * unitVec t φ 0,r * unitVec t φ 1,r * unitVec t φ 2)
  simp [coords, polarCoord_symm_apply,unitVec,mul_assoc]

def box : Set Triple :=
  Ioi (0:ℝ) ×ˢ (Ioo (-1:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)

theorem coords_inj : Set.InjOn coords box := by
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

theorem coords_full : coords '' box =ᵐ[volume] (Set.univ : Set Triple) := by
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

lemma triple_det (L : Triple →L[ℝ] Triple) :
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

end Coordinates
end Angular
end
end AtomicIonization.Unconditional
