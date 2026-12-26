module

public import FormalChemResearch.UniversalIonization.Spectral.RealPauliOccupation
public import FormalChemResearch.UniversalIonization.SecondPeriod.SpectralFramework

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Filter Set OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000

namespace Angular

/- The Fourier coefficient and moving-frame lemmas from RealAngularS0 are
private. Their local versions below use the same area coordinates. -/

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

private lemma primitive_data {g : ℝ → ℝ} (hg : Continuous g)
    (hz : (∫ t in Icc (-1 : ℝ) 1, g t) = 0) :
    ∃ H : ℝ → ℝ, Continuous H ∧ H (-1) = 0 ∧ H 1 = 0 ∧ ∀ t, HasDerivAt H (g t) t := by
  refine ⟨_, continuous_iff_continuousAt.mpr (fun t => (primitive_deriv hg t).continuousAt),
    by simp, ?_, primitive_deriv hg⟩
  simpa [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
    integral_Icc_eq_integral_Ioc] using hz

private lemma quotient {g : ℝ → ℝ} (hg : Continuous g) (hl : g (-1) = 0) (hr : g 1 = 0)
    (hd : ∀ t, DifferentiableAt ℝ g t) :
    ∃ L : ℝ → ℝ, Continuous L ∧ L (-1) = deriv g (-1)/2 ∧ L 1 = -deriv g 1/2 ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, L t = g t/(1-t^2) := by
  have ds (x) : Continuous (dslope g x) :=
    continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr ⟨hg.continuousOn,hd x⟩)
  refine ⟨fun t => (dslope g (-1) t - dslope g 1 t)/2, ((ds _).sub (ds _)).div_const _,
    ?_, ?_, ?_⟩
  · simp [dslope_of_ne _ (by norm_num : (-1:ℝ) ≠ 1),slope_def_module,hl,hr]
  · simp [dslope_of_ne _ (by norm_num : (1:ℝ) ≠ -1),slope_def_module,hl,hr]
  intro t ht
  have h1 := ht.1.ne'
  have h2 := ht.2.ne
  have h3 : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  simp only [dslope_of_ne _ h1,dslope_of_ne _ h2,slope_def_module,hl,hr,smul_eq_mul,sub_zero]
  field_simp
  ring

/-- A common primitive for both exceptional Fourier modes.  The two squares are
(g' + 2tg/A + 4L)² and 4(g + 4tL)²/A, where A = 1-t² and (AL)' = g. -/
private lemma associated_sos {g w : ℝ → ℝ} (hg : Continuous g)
    (hl : g (-1) = 0) (hr : g 1 = 0) (hz : (∫ t in Icc (-1 : ℝ) 1, g t) = 0)
    (hw : Continuous w) (wl : w (-1) = 0) (wr : w 1 = 0)
    (he : ∀ t ∈ Ioo (-1 : ℝ) 1, w t = g t ^ 2 / (1-t^2)) :
    ∃ B : ℝ → ℝ, Continuous B ∧ B (-1) = 0 ∧ B 1 = 0 ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ d, HasDerivAt g d t →
        ∃ b, HasDerivAt B b t ∧ 0 ≤ d^2 - 6*g t^2/(1-t^2) + b := by
  obtain ⟨H,hH,hL,hR,hD⟩ := primitive_data hg hz
  obtain ⟨L,hc,hl',hr',hE⟩ := quotient hH hL hR (fun t => (hD t).differentiableAt)
  rw [(hD _).deriv,hl,zero_div] at hl'
  rw [(hD _).deriv,hr,neg_zero,zero_div] at hr'
  let B := fun t => 2*t*w t + 8*g t*L t + 16*t*(L t)^2
  refine ⟨B, by unfold B; fun_prop, by simp [B,wl,hl'], by simp [B,wr,hr'], ?_⟩
  intro t ht d hd
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hi := hasDerivAt_id' t
  have hA := (hi.pow 2).const_sub 1
  have hL' := ((hD t).div hA ha.ne').congr_of_eventuallyEq
    (show L =ᶠ[𝓝 t] fun x => H x / (1-x^2) from
      Eventually.mono (isOpen_Ioo.mem_nhds ht) hE)
  have hw' := ((hd.pow 2).div hA ha.ne').congr_of_eventuallyEq
    (show w =ᶠ[𝓝 t] fun x => g x ^ 2 / (1-x^2) from
      Eventually.mono (isOpen_Ioo.mem_nhds ht) he)
  refine ⟨_, (((hi.const_mul 2).mul hw').add ((hd.const_mul 8).mul hL')).add
    ((hi.const_mul 16).mul (hL'.pow 2)), ?_⟩
  have hs := add_nonneg (sq_nonneg (d + 2*t*g t/(1-t^2) + 4*L t))
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg (g t + 4*t*L t))) ha.le)
  convert hs using 1
  simp only [Pi.pow_apply, he t ht, (eq_div_iff ha.ne').mp (hE t ht) |>.symm]
  field_simp
  ring

theorem axial_sos_six {h E : ℝ → ℝ} (hc : Continuous h) (he : Continuous E)
    (hz : (∫ t in Icc (-1 : ℝ) 1, h t) = 0)
    (hm : (∫ t in Icc (-1 : ℝ) 1, t*h t) = 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ d, HasDerivAt h d t ∧ (1-t^2)*d^2 ≤ E t) :
    6 * (∫ t in Icc (-1 : ℝ) 1, (h t)^2) ≤ ∫ t in Icc (-1 : ℝ) 1, E t := by
  obtain ⟨H,hH,hl,hr,hD⟩ := primitive_data hc hz
  have h0 : (∫ t in Icc (-1 : ℝ) 1, H t) = 0 := by
    have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1:ℝ)) (b := 1)
      (fun t _ => hasDerivAt_id' t) (fun t _ => hD t)
      (continuous_const.intervalIntegrable ..) (hc.intervalIntegrable ..)
    simp only [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
      ← integral_Icc_eq_integral_Ioc,hl,hr,hm,one_mul,mul_zero,sub_zero,zero_sub] at hh
    exact neg_eq_zero.mp hh.symm
  obtain ⟨L,hcL,_,_,hL⟩ := quotient hH hl hr (fun t => (hD t).differentiableAt)
  obtain ⟨B,hB,hb₁,hb₂,hs⟩ := associated_sos hH hl hr h0 (w := fun t => H t * L t)
    (hH.mul hcL) (by simp [hl]) (by simp [hr]) (by
      intro t ht
      rw [hL t ht,sq (H t),mul_div_assoc])
  rw [← sub_nonneg, ← integral_const_mul, ← integral_sub he.integrableOn_Icc
    ((show Continuous fun t => (h t)^2 from hc.pow 2).integrableOn_Icc.const_mul _)]
  refine integrate_sos (B := fun t => 12*h t*H t + 6*B t) (by fun_prop)
    (by fun_prop) (by simp [hl,hb₁]) (by simp [hr,hb₂]) ?_
  intro t ht
  obtain ⟨d,hd,hle⟩ := hd t ht
  obtain ⟨b,hb,hg⟩ := hs t ht _ (hD t)
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  refine ⟨_, ((hd.const_mul 12).mul (hD t)).add (hb.const_mul 6), ?_⟩
  convert add_nonneg (sub_nonneg.mpr hle) (add_nonneg
    (mul_nonneg ha.le (sq_nonneg (d+6*H t/(1-t^2)))) (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hg)) using 1
  field_simp
  ring

theorem first_sos_six {h E : ℝ → ℝ} (hc : Continuous h) (he : Continuous E)
    (hl : h (-1) = 0) (hr : h 1 = 0)
    (hz : (∫ t in Icc (-1 : ℝ) 1, Real.sqrt (1-t^2)*h t) = 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ d, HasDerivAt h d t ∧
      (1-t^2)*d^2 + 1/(1-t^2)*(h t)^2 ≤ E t) :
    6 * (∫ t in Icc (-1 : ℝ) 1, (h t)^2) ≤ ∫ t in Icc (-1 : ℝ) 1, E t := by
  obtain ⟨B,hB,hb₁,hb₂,hs⟩ := associated_sos (g := fun t => Real.sqrt (1-t^2)*h t)
    (by fun_prop) (by simp [hl]) (by simp [hr]) hz (w := fun t => h t ^ 2)
    (hc.pow 2) (by simp [hl]) (by simp [hr]) (by
      intro t ht
      have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
      rw [mul_pow,Real.sq_sqrt ha.le,mul_div_cancel_left₀ _ ha.ne'])
  rw [← sub_nonneg, ← integral_const_mul, ← integral_sub he.integrableOn_Icc
    ((show Continuous fun t => (h t)^2 from hc.pow 2).integrableOn_Icc.const_mul _)]
  refine integrate_sos (B := fun t => B t - t*h t^2) (by fun_prop)
    (by fun_prop) (by simp [hl,hb₁]) (by simp [hr,hb₂]) ?_
  intro t ht
  obtain ⟨d,hd,hle⟩ := hd t ht
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hp := Real.sqrt_pos.mpr ha
  have hi := hasDerivAt_id' t
  obtain ⟨b,hb,hg⟩ := hs t ht _ ((((hi.pow 2).const_sub 1).sqrt ha.ne').mul hd)
  refine ⟨_, hb.sub (hi.mul (hd.pow 2)), ?_⟩
  convert add_nonneg (sub_nonneg.mpr hle) hg using 1
  simp only [Pi.pow_apply]
  field_simp
  ring_nf
  simp only [show Real.sqrt (1-t^2)^4 = (1-t^2)^2 by rw [show (4:ℕ) = 2*2 by rfl,
    pow_mul,Real.sq_sqrt ha.le],Real.sq_sqrt ha.le]
  ring

theorem higher_sos_six {h E : ℝ → ℝ} {m : ℝ} (hm : 4 ≤ m^2)
    (hc : Continuous h) (he : Continuous E) (hl : h (-1) = 0) (hr : h 1 = 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ d, HasDerivAt h d t ∧
      (1-t^2)*d^2 + m^2/(1-t^2)*(h t)^2 ≤ E t) :
    6 * (∫ t in Icc (-1 : ℝ) 1, (h t)^2) ≤ ∫ t in Icc (-1 : ℝ) 1, E t := by
  let B := fun t => 2*t*(h t)^2
  rw [← sub_nonneg, ← integral_const_mul, ← integral_sub he.integrableOn_Icc
    ((show Continuous fun t => (h t)^2 from hc.pow 2).integrableOn_Icc.const_mul _)]
  refine integrate_sos (B := B) (by fun_prop) (by unfold B; fun_prop)
    (by simp [B,hl]) (by simp [B,hr]) ?_
  intro t ht
  obtain ⟨d,hd,hde⟩ := hd t ht
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  refine ⟨_, ((hasDerivAt_id' t).const_mul 2).mul (hd.pow 2), ?_⟩
  have hs := add_nonneg (mul_nonneg ha.le (sq_nonneg (d + 2*t*h t/(1-t^2))))
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hm) ha.le) (sq_nonneg (h t)))
  convert add_nonneg (sub_nonneg.mpr hde) hs using 1
  field_simp
  ring


private theorem mode_six {h b c : ℝ → ℂ} {m : ℤ}
    (hh : Continuous h) (hb : Continuous b) (hc : Continuous c)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt h ((Real.sqrt (1-t^2))⁻¹ • b t) t)
    (hz : m = 0 → (∫ t in (Icc (-1 : ℝ) 1), h t) = 0)
    (hz' : m = 0 → (∫ t in Icc (-1 : ℝ) 1, t • h t) = 0)
    (hw : m^2 = 1 → (∫ t in Icc (-1 : ℝ) 1, Real.sqrt (1-t^2) • h t) = 0)
    (hp : m ≠ 0 → h (-1) = 0 ∧ h 1 = 0)
    (hm : m ≠ 0 → ∀ t ∈ Ioo (-1 : ℝ) 1,
      (m:ℝ) • h t = Real.sqrt (1-t^2) • c t) :
    6 * (∫ t in (Icc (-1 : ℝ) 1), ‖h t‖^2) ≤ (∫ t in (Icc (-1 : ℝ) 1), ‖b t‖^2) + ∫ t in (Icc (-1 : ℝ) 1), ‖c t‖^2 := by
  let A (p : ℂ →L[ℝ] ℝ) (t : ℝ) := (p (b t))^2 + (p (c t))^2
  have hv (p : ℂ →L[ℝ] ℝ) : 6 * (∫ t in (Icc (-1 : ℝ) 1), (p (h t))^2) ≤ ∫ t in (Icc (-1 : ℝ) 1), A p t := by
    have h1 (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
        ∃ d, HasDerivAt (fun s => p (h s)) d t ∧ (1-t^2)*d^2 = (p (b t))^2 := by
      have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
      refine ⟨_,p.hasFDerivAt.comp_hasDerivAt t (hd t ht),?_⟩
      rw [map_smul,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt ha.le]
      field_simp
    by_cases h0 : m = 0
    · refine axial_sos_six (by fun_prop) (by unfold A; fun_prop) ?_ ?_ ?_
      · rw [p.integral_comp_comm hh.integrableOn_Icc,hz h0,map_zero]
      · have H := congrArg p (hz' h0)
        rw [← p.integral_comp_comm (Continuous.integrableOn_Icc (by fun_prop)),map_zero] at H
        simpa only [map_smul,smul_eq_mul] using H
      intro t ht
      obtain ⟨d,hd,he⟩ := h1 t ht
      exact ⟨d,hd,he.le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    · have hd' (t) (ht : t ∈ Ioo (-1 : ℝ) 1) :
          ∃ d, HasDerivAt (fun s => p (h s)) d t ∧
            (1-t^2)*d^2 + (m:ℝ)^2/(1-t^2)*(p (h t))^2 ≤ A p t := by
        obtain ⟨d,hd,he⟩ := h1 t ht
        refine ⟨d,hd,?_⟩
        rw [he]
        have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
        have H := congrArg p (hm h0 t ht)
        simp only [map_smul, smul_eq_mul] at H
        unfold A
        rw [div_mul_eq_mul_div, ← mul_pow, H, mul_pow, Real.sq_sqrt ha.le,
          mul_div_cancel_left₀ _ ha.ne']
      by_cases h2 : m^2 = 1
      · rw [show (m:ℝ)^2 = 1 by exact_mod_cast h2] at hd'
        refine first_sos_six (by fun_prop) (by unfold A; fun_prop)
          (by simp [(hp h0).1]) (by simp [(hp h0).2]) ?_ hd'
        have H := congrArg p (hw h2)
        rw [← p.integral_comp_comm (Continuous.integrableOn_Icc (by fun_prop)),map_zero] at H
        simpa only [map_smul,smul_eq_mul] using H
      have h4 : 4 ≤ m^2 := by
        rcases lt_or_gt_of_ne h0 with h | h
        · have : m ≤ -2 := by
            by_contra! ht
            have hneg : m = -1 := by omega
            simp [hneg] at h2
          nlinarith
        · have : 2 ≤ m := by
            by_contra! ht
            have hpos : m = 1 := by omega
            simp [hpos] at h2
          nlinarith
      exact higher_sos_six (m := (m:ℝ)) (by exact_mod_cast h4) (by fun_prop)
        (by unfold A; fun_prop) (by simp [(hp h0).1]) (by simp [(hp h0).2]) hd'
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

abbrev Angle := ℝ × ℝ
def coord (i : Fin 3) (z : Angle) := omegaVec z i

theorem coord_cont (i : Fin 3) : Continuous (coord i) :=
  (PiLp.continuous_apply 2 _ i).comp unitVec_cont


private lemma moment_coeff {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hz : ∀ i : Fin 3, (∫ z in angles, coord i z • Function.uncurry f z) = 0)
    {m : ℤ} {w : ℝ → ℝ} (hw : Continuous w) (u v : Fin 3) (a : ℂ)
    (he : ∀ z : Angle,
      (w z.1 : ℂ) * fourier (-m) (z.2 : AddCircle (Real.pi - -Real.pi)) =
        (coord u z : ℂ) + a * coord v z) :
    (∫ t in Icc (-1 : ℝ) 1, w t • coeff f m t) = 0 := by
  have : Fact (0 < Real.pi - -Real.pi) := ⟨sub_pos.mpr lng_lt⟩
  let g := fun t (x : ℝ) => w t •
    (fourier (-m) (x : AddCircle (Real.pi - -Real.pi)) • f t x)
  have hg : Continuous (Function.uncurry g) := by
    change Continuous (fun z : Angle => w z.1 •
      (fourier (-m) (z.2 : AddCircle (Real.pi - -Real.pi)) • Function.uncurry f z))
    fun_prop
  have hi (i) : IntegrableOn (fun z => coord i z • Function.uncurry f z) angles := ((coord_cont i).smul hf).continuousOn.integrableOn_compact
    (μ := volume) angle_compact
  have H : sphereInt g = 0 := by
    rw [sphereInt_eq hg]
    have h : Function.uncurry g = fun z => coord u z • Function.uncurry f z +
        a * (coord v z • Function.uncurry f z) := by
      funext z
      simp only [Function.uncurry,g,Complex.real_smul,smul_eq_mul,← mul_assoc,he z,add_mul]
    rw [h,integral_add (hi u) ((hi v).const_mul a), integral_const_mul,hz,hz,mul_zero,add_zero]
  simp only [coeff,fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le lng_lt.le,
    ← integral_Icc_eq_integral_Ioc]
  simp_rw [smul_comm (w _) (1 / (Real.pi - -Real.pi) : ℝ)]
  rw [integral_smul]
  simp only [sphereInt,g,integral_smul] at H
  rw [H,smul_zero]

private lemma first_fourier (m : ℤ) (hm : m^2 = 1) (x : ℝ) :
    fourier (-m) (x : AddCircle (Real.pi - -Real.pi)) =
      Real.cos x + (-(m:ℂ) * Complex.I) * Real.sin x := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [fourier_coe_apply]
  rcases sq_eq_one_iff.mp hm with rfl | rfl
  · push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * -1 * x / (Real.pi - -Real.pi) =
      -(x:ℂ) * Complex.I by field_simp; ring,Complex.exp_mul_I]
    simp [mul_comm]
  · push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 * x / (Real.pi - -Real.pi) =
      (x:ℂ) * Complex.I by field_simp; ring,Complex.exp_mul_I]
    simp [mul_comm]

/-- Second Poincaré inequality in the area coordinates t = cos θ and longitude φ.
The arguments b and c are derivatives along the two orthonormal tangent vectors. -/
theorem sphere_poincare_six {f b c : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hb : Continuous (Function.uncurry b)) (hc : Continuous (Function.uncurry c))
    (hmean : sphereInt f = 0)
    (hz : ∀ i : Fin 3, (∫ z in angles, coord i z • Function.uncurry f z) = 0)
    (hper : ∀ t ∈ (Icc (-1 : ℝ) 1), f t Real.pi = f t (-Real.pi))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x,
      HasDerivAt (fun u => f u x) ((Real.sqrt (1-t^2))⁻¹ • b t x) t)
    (hφ : ∀ t ∈ (Icc (-1 : ℝ) 1), ∀ x, HasDerivAt (f t) (Real.sqrt (1-t^2) • c t x) x) :
    6 * sphereInt (fun t x => ‖f t x‖^2) ≤
      sphereInt (fun t x => ‖b t x‖^2) + sphereInt (fun t x => ‖c t x‖^2) := by
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (sub_pos.mpr lng_lt))
  rw [mul_left_comm, mul_add]
  refine hasSum_le ?_ ((coeff_parseval hf).mul_left 6)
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
  refine mode_six (m := m) (coeff_cont hf m) (coeff_cont hb m) hc'
    (latitude_coeff hf hb hd m) ?_ ?_ ?_ ?_ (fun h t ht => hm h t (Ioo_subset_Icc_self ht))
  · rintro rfl
    simp only [coeff,fourierCoeffOn_eq_integral,neg_zero,fourier_zero,
      one_smul,intervalIntegral.integral_of_le lng_lt.le, ← integral_Icc_eq_integral_Ioc,
      integral_smul]
    unfold sphereInt at hmean
    rw [hmean,smul_zero]
  · rintro rfl
    apply moment_coeff hf hz continuous_id 0 0 0
    intro z
    simp [coord,omegaVec,Function.uncurry,unitVec]
  · intro h
    apply moment_coeff hf hz (by fun_prop) 1 2 (-(m:ℂ) * Complex.I)
    intro z
    rw [first_fourier m h]
    simp [coord,omegaVec,Function.uncurry,unitVec]
    ring
  · intro h
    constructor
    · simpa [h] using hm h (-1) (by norm_num)
    · simpa [h] using hm h 1 (by norm_num)

private lemma as_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in Icc a b, f t) = ∫ t in a..b, f t := by
  rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]

private lemma lng_cos : (∫ x in Icc (-Real.pi) Real.pi, Real.cos x) = 0 := by
  rw [as_interval lng_lt.le,integral_cos]
  simp

private lemma lng_sin : (∫ x in Icc (-Real.pi) Real.pi, Real.sin x) = 0 := by
  rw [as_interval lng_lt.le,integral_sin]
  simp

theorem coord_zero (i : Fin 3) : (∫ z in angles, coord i z) = 0 := by
  rw [Measure.volume_eq_prod,setIntegral_prod _
    ((coord_cont i).continuousOn.integrableOn_compact angle_compact)]
  fin_cases i
  · simp only [coord,omegaVec,Function.uncurry_apply_pair,unitVec]
    change (∫ t in Icc (-1 : ℝ) 1, ∫ _x in Icc (-Real.pi) Real.pi, t) = 0
    simp only [setIntegral_const,smul_eq_mul]
    rw [integral_const_mul]
    rw [as_interval (by norm_num : (-1 : ℝ) ≤ 1),integral_id]
    norm_num
  · change (∫ t in Icc (-1 : ℝ) 1, ∫ x in Icc (-Real.pi) Real.pi,
      Real.sqrt (1-t^2) * Real.cos x) = 0
    simp only [integral_const_mul,lng_cos,mul_zero,integral_zero]
  · change (∫ t in Icc (-1 : ℝ) 1, ∫ x in Icc (-Real.pi) Real.pi,
      Real.sqrt (1-t^2) * Real.sin x) = 0
    simp only [integral_const_mul,lng_sin,mul_zero,integral_zero]

private lemma second_latitude :
    (∫ t in Icc (-1 : ℝ) 1, Real.sqrt (1-t^2)^2) = 4/3 := by
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun t : ℝ => 1-t^2)
    (fun t ht => Real.sq_sqrt (by nlinarith [ht.1,ht.2])),
    integral_sub (integrable_const _) ((show Continuous (fun t : ℝ => t^2) by fun_prop).integrableOn_Icc),
    setIntegral_const,Real.volume_real_Icc,as_interval (by norm_num : (-1:ℝ) ≤ 1),integral_pow]
  norm_num

private lemma longitude_pair (t : ℝ) :
    (∫ x in Icc (-Real.pi) Real.pi, Real.sqrt (1-t^2) * Real.sin x *
      (Real.sqrt (1-t^2) * Real.cos x)) = 0 := by
  simp_rw [mul_mul_mul_comm (Real.sqrt _) (Real.sin _) (Real.sqrt _)]
  rw [integral_const_mul,as_interval lng_lt.le,integral_sin_mul_cos₁]
  simp

private lemma coord_mixed {i j : Fin 3} (hij : j < i) :
    (∫ z in angles, coord i z * coord j z) = 0 := by
  rw [Measure.volume_eq_prod,setIntegral_prod _
    ((show Continuous (fun z => coord i z * coord j z) from (coord_cont i).mul (coord_cont j)).continuousOn.integrableOn_compact angle_compact)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp [coord,omegaVec,unitVec,integral_mul_const,integral_const_mul,lng_cos,lng_sin,
      longitude_pair]

theorem coord_gram (i j : Fin 3) :
    (∫ z in angles, coord i z * coord j z) = if i = j then 4 * Real.pi / 3 else 0 := by
  split_ifs with hij
  · subst j
    rw [Measure.volume_eq_prod,setIntegral_prod _
      ((show Continuous (fun z => coord i z * coord i z) from (coord_cont i).mul (coord_cont i)).continuousOn.integrableOn_compact angle_compact)]
    simp_rw [← sq]
    fin_cases i
    · change (∫ t in Icc (-1 : ℝ) 1, ∫ _x in Icc (-Real.pi) Real.pi, t^2) = _
      simp only [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_pos.mpr lng_lt).le,
        smul_eq_mul,integral_const_mul]
      rw [as_interval (by norm_num : (-1:ℝ) ≤ 1),integral_pow]
      push_cast
      ring
    · change (∫ t in Icc (-1 : ℝ) 1, ∫ x in Icc (-Real.pi) Real.pi,
        (Real.sqrt (1-t^2)*Real.cos x)^2) = _
      simp only [mul_pow,integral_const_mul,integral_mul_const,second_latitude]
      rw [as_interval lng_lt.le,integral_cos_sq]
      simp
      ring
    · change (∫ t in Icc (-1 : ℝ) 1, ∫ x in Icc (-Real.pi) Real.pi,
        (Real.sqrt (1-t^2)*Real.sin x)^2) = _
      simp only [mul_pow,integral_const_mul,integral_mul_const,second_latitude]
      rw [as_interval lng_lt.le,integral_sin_sq]
      simp
      ring
  rcases lt_or_gt_of_ne hij with h | h
  · simpa only [mul_comm] using coord_mixed h
  exact coord_mixed h

open Occupation

def pWeight : ℝ := 4 * Real.pi / 3
theorem pWeight_pos : 0 < pWeight := by unfold pWeight; positivity

def moment (i : Fin 3) (f : Space → ℂ) (r : ℝ) : ℂ :=
  ∫ z in angles, coord i z • f (r • omegaVec z)

def pAvg (i : Fin 3) (f : Space → ℂ) (r : ℝ) : ℂ :=
  pWeight⁻¹ • moment i f r

variable {f g : Space → ℂ} {D L : Space → Deriv3}

theorem pAvg_smooth (i : Fin 3) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pAvg i f) := by
  have h := smooth_integral angle_compact (μ := volume)
    (g := fun z => (coord i z : ℂ))
    ((Complex.continuous_ofReal.comp (coord_cont i)).continuousOn.integrableOn_compact angle_compact)
    unitVec_cont (F := fun p : ℝ × Space => f (p.1 • p.2))
    (hf.comp (contDiff_fst.smul contDiff_snd))
  unfold pAvg moment
  simpa only [Complex.real_smul,smul_eq_mul] using h.const_smul (pWeight⁻¹ : ℝ)

theorem pAvg_compact (i : Fin 3) (hc : HasCompactSupport f) : HasCompactSupport (pAvg i f) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hc.isCompact.isBounded
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) ?_
  intro r hr
  unfold pAvg moment
  rw [setIntegral_eq_zero_of_forall_eq_zero,smul_zero]
  intro z hz
  have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  rw [image_eq_zero_of_notMem_tsupport (f := f), smul_zero]
  exact fun hm => hr (by simpa [norm_smul,hw] using hR hm)

theorem pAvg_odd (i : Fin 3) (hf : Continuous f) : Function.Odd (pAvg i f) := by
  let F := fun x : Space => x i • f x
  have hF : Continuous F := (PiLp.continuous_apply 2 _ i).smul hf
  have h (r) : sphereAvg F r = (4*Real.pi)⁻¹ • (r • moment i f r) := by
    unfold sphereAvg
    rw [sphereInt_eq (F := fun t x => F (r • unitVec t x))
      (hF.comp (unitVec_cont.const_smul r))]
    simp only [Function.uncurry,F,PiLp.smul_apply,smul_eq_mul,mul_smul,integral_smul,
      moment,coord,omegaVec]
  intro r
  by_cases hr : r = 0
  · subst r
    simp only [pAvg,moment,zero_smul,integral_smul_const,coord_zero,smul_zero,neg_zero]
  have he := sphereAvg_even F r
  rw [h,h,neg_smul,← smul_neg] at he
  have he' := smul_right_injective ℂ (inv_ne_zero (by positivity : (4:ℝ)*Real.pi ≠ 0)) he
  have he'' := smul_right_injective ℂ hr he'
  rw [pAvg,pAvg,← he'',smul_neg,neg_neg]

lemma smooth_divide {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (dslope p 0) := by
  have hd := (contDiff_infty_iff_deriv.mp hp).2
  have hi := smooth_integral (K := Icc (0:ℝ) 1) isCompact_Icc (μ := volume)
    (g := fun _ => (1:ℂ)) (continuous_const.integrableOn_Icc) continuous_id
    (F := fun z : ℝ × ℝ => deriv p (z.1*z.2)) (hd.comp (contDiff_fst.mul contDiff_snd))
  simp only [one_smul,id_eq] at hi
  convert hi using 1
  funext r
  by_cases hr : r = 0
  · simp [hr, Real.volume_real_Icc]
  apply smul_right_injective ℂ hr
  dsimp only
  rw [← integral_smul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h (t : ℝ) : HasDerivAt (fun u => p (r*u)) (r • deriv p (r*t)) t := by
    simpa using! (hp.differentiable (by simp) (r*t)).hasDerivAt.scomp t
      ((hasDerivAt_id' t).const_mul r)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((show Continuous (fun x => r • deriv p (r*x)) by fun_prop).intervalIntegrable ..)]
  simpa using sub_smul_dslope p 0 r

/-- The even profile multiplying xᵢ. Its signed radial amplitude is pAvg,
including at the origin, by pProject_ray. -/
def pProject (i : Fin 3) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Profile := by
  have ho := pAvg_odd i hf.continuous
  have hz : pAvg i f 0 = 0 := by
    have h := ho 0
    rw [neg_zero] at h
    linear_combination (norm := module) (1/2:ℝ) • h
  refine ⟨dslope (pAvg i f) 0,smooth_divide (pAvg_smooth i hf),?_,?_⟩
  · refine HasCompactSupport.intro ((pAvg_compact i hc).isCompact.insert 0) ?_
    intro r hr
    simp only [mem_insert_iff,not_or] at hr
    simp [dslope_of_ne _ hr.1,slope_def_module,hz,image_eq_zero_of_notMem_tsupport hr.2]
  intro r
  by_cases hr : r = 0
  · simp [hr]
  simp [dslope_of_ne _ hr,dslope_of_ne _ (neg_ne_zero.mpr hr),slope_def_module,hz,ho r]

def pRay (p : Profile) (r : ℝ) := r • p.val r
def pSpatial (i : Fin 3) (p : Profile) (x : Space) := x i • p.val ‖x‖

theorem pProject_ray (i : Fin 3) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    pRay (pProject i hf hc) = pAvg i f := by
  funext r
  have hz : pAvg i f 0 = 0 := by
    have h := pAvg_odd i hf.continuous 0
    rw [neg_zero] at h
    linear_combination (norm := module) (1/2:ℝ) • h
  simpa [pRay,pProject,hz] using sub_smul_dslope (pAvg i f) 0 r

theorem pRay_smooth (p : Profile) : ContDiff ℝ ∞ (pRay p) :=
  contDiff_id.smul p.property.1

theorem pRay_compact (p : Profile) : HasCompactSupport (pRay p) :=
  p.property.2.1.smul_left (f := fun r : ℝ => r)

theorem pSpatial_ray (i : Fin 3) (p : Profile) {r : ℝ} {w : Space} (hw : ‖w‖ = 1) :
    pSpatial i p (r • w) = w i • pRay p r := by
  have he : p.val |r| = p.val r := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,p.property.2.2 r]
  simp only [pSpatial,pRay,PiLp.smul_apply,smul_eq_mul,norm_smul,hw,mul_one,
    Real.norm_eq_abs,he,mul_smul,smul_comm r (w i)]

/-- Spatial regularity for the polar change of variables, including the
smooth extensions of profiles along signed lines through the origin. -/
structure Wave (f : Space → ℂ) (D : Space → Deriv3) : Prop extends Regular f D where
  diff : ∀ x, x ≠ 0 → HasFDerivAt f (D x) x
  ray : ∀ w : Space, ‖w‖ = 1 → ContDiff ℝ ∞ (fun r : ℝ => f (r • w))

theorem Wave.sub (h : Wave f D) (k : Wave g L) : Wave (f-g) (D-L) :=
  ⟨h.toRegular.sub k.toRegular,fun x hx => (h.diff x hx).sub (k.diff x hx),
    fun w hw => (h.ray w hw).sub (k.ray w hw)⟩

private theorem radial_diff (p : Profile) {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (spatial p) (radialGrad p.val x) x := by
  have hd : DifferentiableAt ℝ (spatial p) x :=
    (p.property.1.differentiable (by simp) _).comp x (differentiableAt_id.norm ℝ hx)
  have h := radial_regular p.property.1 p.property.2.1 p.property.2.2
  have he : fderiv ℝ (spatial p) x = radialGrad p.val x := by
    ext v : 1
    have hv : (∑ i, v i • spaceDirections i) = v := by
      ext j
      simp [spaceDirections,Pi.single_apply]
    rw [← hv]
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (v i • ·)
      ((hd.hasFDerivAt.hasLineDerivAt _).unique (h.line x hx i))
  exact he ▸ hd.hasFDerivAt

theorem wave_angular (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Wave (angPart f) (fderiv ℝ f - radialGrad (sphereAvg f)) := by
  refine ⟨ang_regular hf hc,fun x hx =>
    ((hf.differentiable (by simp) x).hasFDerivAt.sub (radial_diff (project hf hc) hx)),?_⟩
  intro w hw
  have he (r : ℝ) : radialPart f (r • w) = sphereAvg f r := by
    simp only [radialPart,norm_smul,Real.norm_eq_abs,hw,mul_one]
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,sphereAvg_even f r]
  simp only [angPart,he]
  exact (hf.comp (contDiff_id.smul contDiff_const)).sub (sphereAvg_smooth hf)

def pGrad (i : Fin 3) (p : Profile) (x : Space) : Deriv3 :=
  x i • radialGrad p.val x + (EuclideanSpace.proj i).smulRight (spatial p x)

theorem p_wave (i : Fin 3) (p : Profile) : Wave (pSpatial i p) (pGrad i p) := by
  have hv : Continuous (spatial p) := p.property.1.continuous.comp continuous_norm
  have hi : Continuous (fun x : Space => x i) := PiLp.continuous_apply 2 _ i
  have hr := radial_regular p.property.1 p.property.2.1 p.property.2.2
  have hd (x) (hx : x ≠ 0) : HasFDerivAt (pSpatial i p) (pGrad i p x) x :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.smul (radial_diff p hx)
  refine ⟨⟨hi.smul hv,hr.compact.smul_left (f := fun x : Space => x i),?_,?_,fun x hx _ => (hd x hx).hasLineDerivAt _⟩,
    hd,?_⟩
  · exact (hi.smul hr.derivative).add ((ContinuousLinearMap.smulRightL ℝ Space ℂ (EuclideanSpace.proj i)).continuous.comp hv)
  · refine HasCompactSupport.intro (hr.support.isCompact.union hr.compact.isCompact) ?_
    intro x hx
    rw [mem_union,not_or] at hx
    have hz : spatial p x = 0 := image_eq_zero_of_notMem_tsupport hx.2
    ext v : 1
    simp [pGrad,hz,image_eq_zero_of_notMem_tsupport hx.1]
  intro w hw
  simp_rw [pSpatial_ray i p hw]
  exact (pRay_smooth p).const_smul _

theorem pSpatial_moment (i j : Fin 3) (p : Profile) (r : ℝ) :
    moment i (pSpatial j p) r = (if i = j then pWeight else 0) • pRay p r := by
  unfold moment pWeight
  rw [← coord_gram,← integral_smul_const]
  refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
  rw [pSpatial_ray j p (show ‖omegaVec z‖ = 1 from unitVec_norm hz.1 _),mul_smul]
  rfl

def MeanZero (g : Space → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → (∫ z in angles, g (r • omegaVec z)) = 0

theorem pSpatial_mean (i : Fin 3) (p : Profile) : MeanZero (pSpatial i p) := by
  intro r _
  refine Eq.trans ?_ ((integral_smul_const (μ := volume.restrict angles) (coord i) (pRay p r)).trans
    (by rw [coord_zero,zero_smul]))
  exact setIntegral_congr_fun angle_compact.measurableSet fun z hz =>
    pSpatial_ray i p (unitVec_norm hz.1 _)

lemma angle_int {E : Type} [NormedAddCommGroup E] {F : Angle → E}
    (h : Continuous F) : IntegrableOn F angles := h.continuousOn.integrableOn_compact angle_compact

theorem MeanZero.sub (h : MeanZero f) (k : MeanZero g) (hf : Continuous f) (hg : Continuous g) :
    MeanZero (f-g) := by
  intro r hr
  simp only [Pi.sub_apply]
  have hf' : IntegrableOn (fun z => f (r • omegaVec z)) angles :=
    angle_int (hf.comp (unitVec_cont.const_smul r))
  have hg' : IntegrableOn (fun z => g (r • omegaVec z)) angles :=
    angle_int (hg.comp (unitVec_cont.const_smul r))
  rw [integral_sub hf' hg',h r hr,k r hr,sub_zero]

theorem moment_sub (i : Fin 3) (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    moment i (f-g) r = moment i f r - moment i g r := by
  simp only [moment,Pi.sub_apply,smul_sub]
  exact integral_sub (angle_int ((coord_cont i).smul (hf.comp (unitVec_cont.const_smul r))))
    (angle_int ((coord_cont i).smul (hg.comp (unitVec_cont.const_smul r))))


end Angular
end
end AtomicIonization.Unconditional
