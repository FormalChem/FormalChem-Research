import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealPauliOccupation
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.SecondPeriod.SpectralFramework

namespace W4Ionization.Unconditional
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

private lemma lng_lt : -Real.pi < Real.pi := neg_lt_self Real.pi_pos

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

private lemma angle_compact : IsCompact angles := isCompact_Icc.prod isCompact_Icc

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

private lemma smooth_divide {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) :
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

private lemma angle_int {E : Type} [NormedAddCommGroup E] {F : Angle → E}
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

abbrev latVec := Function.uncurry meridian
abbrev lngVec (z : Angle) := parallelVec z.2

def angularNorm (u : Angle → ℂ) := ∫ z in angles, ‖u z‖^2
def evalSphere (f : Space → ℂ) (r : ℝ) (z : Angle) := f (r • omegaVec z)
def evalDir (D : Space → Deriv3) (r : ℝ) (v : Angle → Space) (z : Angle) :=
  D (r • omegaVec z) (v z)

private lemma dir_cont (hd : Continuous D) (r : ℝ) {v : Angle → Space} (hv : Continuous v) :
    Continuous (evalDir D r v) := (hd.comp (unitVec_cont.const_smul r)).clm_apply hv

private lemma val_cont (hf : Continuous f) (r : ℝ) : Continuous (evalSphere f r) :=
  hf.comp (unitVec_cont.const_smul r)

private lemma lng_cont : Continuous lngVec := parallelVec_cont.comp continuous_snd

theorem wave_poincare (h : Wave f D) (h0 : MeanZero f) {r : ℝ} (hr : 0 < r)
    (k : ℝ) (hk : k = 2 ∨ (k = 6 ∧ ∀ i, moment i f r = 0)) :
    k * angularNorm (evalSphere f r) ≤
      r^2 * (angularNorm (evalDir D r latVec) + angularNorm (evalDir D r lngVec)) := by
  let F := fun t φ => f (r • unitVec t φ)
  let B := fun t φ => r • D (r • unitVec t φ) (meridian t φ)
  let C := fun t φ => r • D (r • unitVec t φ) (parallelVec φ)
  have hF : Continuous (Function.uncurry F) := val_cont h.value r
  have hB : Continuous (Function.uncurry B) :=
    (dir_cont h.derivative r meridian_cont).const_smul r
  have hC : Continuous (Function.uncurry C) :=
    (dir_cont h.derivative r lng_cont).const_smul r
  have hz : sphereInt F = 0 := by rw [sphereInt_eq hF]; exact h0 r hr
  have hper (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : F t Real.pi = F t (-Real.pi) := by
    simp [F,unitVec]
  have hn (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (φ : ℝ) : r • unitVec t φ ≠ 0 :=
    norm_pos_iff.mp (by simpa [norm_smul,unitVec_norm ht,abs_of_pos hr] using hr)
  have ht (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (φ : ℝ) :
      HasDerivAt (fun u => F u φ) ((Real.sqrt (1-t^2))⁻¹ • B t φ) t := by
    have H := (h.diff _ (hn _ (Ioo_subset_Icc_self ht) φ)).comp_hasDerivAt t
      ((unitVec_dlat ht φ).const_smul r)
    simpa only [F,B,Function.comp_apply,Pi.smul_apply,map_smul,smul_comm r (Real.sqrt _)⁻¹] using! H
  have hφ (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
      HasDerivAt (F t) (Real.sqrt (1-t^2) • C t φ) φ := by
    have H := (h.diff _ (hn t ht φ)).comp_hasDerivAt φ ((unitVec_dlng t φ).const_smul r)
    simpa only [F,C,Function.comp_apply,Pi.smul_apply,map_smul,smul_comm r (Real.sqrt _)] using! H
  have H : k * sphereInt (fun t x => ‖F t x‖^2) ≤ sphereInt (fun t x => ‖B t x‖^2) +
      sphereInt (fun t x => ‖C t x‖^2) := by
    rcases hk with rfl | ⟨rfl,hm⟩
    · exact sphere_poincare hF hB hC hz hper ht hφ
    exact sphere_poincare_six hF hB hC hz hm hper ht hφ
  rw [sphereInt_eq (F := fun t φ => ‖F t φ‖^2) (by exact hF.norm.pow 2),
    sphereInt_eq (F := fun t φ => ‖B t φ‖^2) (by exact hB.norm.pow 2),
    sphereInt_eq (F := fun t φ => ‖C t φ‖^2) (by exact hC.norm.pow 2)] at H
  simp only [Function.uncurry,B,C,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    integral_const_mul,← mul_add] at H
  exact H

private lemma p_grad_dir (i : Fin 3) (p : Profile) {r : ℝ} (hr : 0 < r)
    {w : Space} (hw : ‖w‖ = 1) (v : Space) :
    pGrad i p (r • w) v =
      (r * w i) • (⟪w,v⟫_ℝ • deriv p.val r) + v i • p.val r := by
  simp only [pGrad,add_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,radialGrad_ray p.property.1 p.property.2.2 hr hw,
    spatial,norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  rfl

private lemma p_grad_ray (i : Fin 3) (p : Profile) {r : ℝ} (hr : 0 < r)
    {w : Space} (hw : ‖w‖ = 1) :
    pGrad i p (r • w) w = w i • deriv (pRay p) r := by
  have hd : HasDerivAt (pRay p) (r • deriv p.val r + (1 : ℝ) • p.val r) r :=
    (hasDerivAt_id' r).smul (p.property.1.differentiable (by simp) r).hasDerivAt
  rw [p_grad_dir i p hr hw,real_inner_self_eq_norm_sq,hw,one_pow,one_smul,hd.deriv,
    one_smul,smul_add,mul_smul,smul_comm r (w i)]

private lemma tangent_sq (i : Fin 3) {z : Angle} (hz : z ∈ angles) :
    latVec z i ^ 2 + lngVec z i ^ 2 = 1 - coord i z ^ 2 := by
  rcases z with ⟨t,φ⟩
  have h : 0 ≤ 1-t^2 := by nlinarith [hz.1.1,hz.1.2]
  fin_cases i <;> simp [latVec,lngVec,coord,omegaVec,meridian,parallelVec,unitVec,
    mul_pow,Real.sq_sqrt h] <;> nlinarith [Real.sin_sq_add_cos_sq φ]

private lemma p_tangent (i : Fin 3) (p : Profile) {r : ℝ} (hr : 0 < r) {z : Angle}
    (hz : z ∈ angles) :
    ‖evalDir (pGrad i p) r latVec z‖^2 + ‖evalDir (pGrad i p) r lngVec z‖^2 =
      (1-coord i z^2) * ‖p.val r‖^2 := by
  have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  have h₁ : ⟪omegaVec z,latVec z⟫_ℝ = 0 := (frame_orth _ _).1
  have h₂ : ⟪omegaVec z,lngVec z⟫_ℝ = 0 := (frame_orth _ _).2
  simp only [evalDir,p_grad_dir i p hr hw,h₁,h₂,zero_smul,smul_zero,zero_add,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← add_mul,tangent_sq i hz]

private theorem area_eq : volume.real angles = 4 * Real.pi := by
  rw [Measure.volume_eq_prod,Measure.real,Measure.prod_prod,ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (by norm_num),max_eq_left (sub_pos.mpr lng_lt).le]
  ring

private lemma sq_int {u : Angle → ℂ} (hu : Continuous u) :
    IntegrableOn (fun z => ‖u z‖^2) angles := angle_int (by fun_prop)

private lemma coord_sq (i : Fin 3) : (∫ z in angles, coord i z ^ 2) = pWeight := by
  simp only [sq,coord_gram,ite_true,pWeight]

private lemma coord_integral (i : Fin 3) (a b : ℝ) :
    (∫ z in angles, coord i z^2 * a + (1-coord i z^2) * b) =
      pWeight * a + 2 * pWeight * b := by
  have hc := coord_cont i
  have : IsFiniteMeasure (volume.restrict angles) :=
    ⟨by simpa using angle_compact.measure_lt_top (μ := volume)⟩
  rw [integral_add (angle_int (by fun_prop)) (angle_int (by fun_prop)),integral_mul_const,
    integral_mul_const, integral_sub (integrable_const _) (angle_int (by fun_prop)),
    coord_sq,setIntegral_const,area_eq,smul_eq_mul]
  unfold pWeight
  ring

theorem p_angular_mass (i : Fin 3) (p : Profile) (r : ℝ) :
    angularNorm (evalSphere (pSpatial i p) r) = pWeight * ‖pRay p r‖^2 := by
  rw [← coord_sq i,← integral_mul_const]
  refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
  rw [evalSphere,pSpatial_ray i p (show ‖omegaVec z‖ = 1 from unitVec_norm hz.1 _),
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

private lemma p_equality (i : Fin 3) (p : Profile) {r : ℝ} (hr : 0 < r) :
    2 * angularNorm (evalSphere (pSpatial i p) r) =
      r^2 * (angularNorm (evalDir (pGrad i p) r latVec) +
        angularNorm (evalDir (pGrad i p) r lngVec)) := by
  have hd := (p_wave i p).derivative
  rw [p_angular_mass,angularNorm,angularNorm,
    ← integral_add (sq_int (dir_cont hd r meridian_cont)) (sq_int (dir_cont hd r lng_cont))]
  have h := coord_integral i 0 (‖p.val r‖^2)
  simp only [mul_zero,zero_add] at h
  rw [setIntegral_congr_fun angle_compact.measurableSet (fun z hz => p_tangent i p hr hz),h,
    pRay,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

def pTransform {β : ℝ} (hβ : 0 < β) : Profile →ₗ[ℂ] RadialTestComplex where
  toFun p := rayTest hβ (pRay p) (pRay_smooth p) (pRay_compact p)
  map_add' p q := by
    apply Subtype.ext
    funext r
    simp only [rayTest,pRay,Submodule.coe_add,Pi.add_apply,smul_add]
  map_smul' a p := by
    apply Subtype.ext
    funext r
    simp only [rayTest,pRay,Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply,
      smul_comm _ a]

private lemma p_density {r : ℝ} (hr : 0 < r) (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    (i : Fin 3) (p : Profile) {z : Angle} (hz : z ∈ angles) :
    let x := r • omegaVec z
    r^2 * energyDensity Z β S τ x (pSpatial i p x) (pGrad i p x) =
      coord i z ^ 2 * rayEnergy Z β S 0 τ (pRay p) r +
      (1-coord i z^2) * ((β+r^2)/2 * ‖pRay p r‖^2) := by
  have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  have hn : ‖r • omegaVec z‖ = r := by simp [norm_smul,hw,abs_of_pos hr]
  have H := p_tangent i p hr hz
  dsimp only [evalDir,latVec,lngVec,Function.uncurry] at H
  dsimp only
  rw [energyDensity_eq,hn,frame_energy _ hz.1 z.2,add_assoc (‖_‖^2),H,
    show unitVec z.1 z.2 = omegaVec z from rfl,
    map_smul,p_grad_ray i p hr hw,pSpatial_ray i p hw]
  simp only [rayEnergy,rayKinetic,Nat.cast_zero,real_inner_smul_left,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,coord]
  rw [show ‖pRay p r‖^2 = r^2 * ‖p.val r‖^2 by
    simp only [pRay,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]]
  field_simp
  ring

/-- Exact p-channel identity. The centrifugal term is 1/r². -/
theorem p_radial_identity {β : ℝ} (hβ : 0 < β) (Z : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    (τ : ℝ) (i : Fin 3) (p : Profile) :
    pWeight * radialFormComplex Z β S 1 τ (pTransform hβ p) =
      qBetaScreened Z β S (pSpatial i p) - τ * ∫ x, ‖pSpatial i p x‖^2 := by
  obtain ⟨hi,he⟩ := (p_wave i p).energy_integral Z β hS τ
  rw [← he,polar_integral hi]
  change pWeight * radialFormComplex Z β S 1 τ
    (rayTest hβ (pRay p) (pRay_smooth p) (pRay_compact p)) = _
  rw [radialForm_eq_rayEnergy hβ Z hS,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [← integral_smul]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun angle_compact.measurableSet (fun z hz =>
    p_density hr Z β S τ i p hz),coord_integral]
  simp only [rayEnergy,Nat.cast_zero,Nat.cast_one]
  ring

private lemma Wave.add_scaled (h : Wave f D) (k : Wave g L) (a : ℝ) :
    Wave (f+a • g) (D+a • L) := by
  have hd (x) (hx : x ≠ 0) : HasFDerivAt (f+a • g) ((D+a • L) x) x :=
    (h.diff x hx).add ((k.diff x hx).const_smul a)
  refine ⟨⟨h.value.add (k.value.const_smul a),
    h.compact.add (k.compact.comp_left (smul_zero a)), h.derivative.add
    (k.derivative.const_smul a),h.support.add (k.support.comp_left (smul_zero a)),
    fun x hx _ => (hd x hx).hasLineDerivAt _⟩,hd,?_⟩
  exact fun w hw => (h.ray w hw).add ((k.ray w hw).const_smul a)

private def pairingAngle (u v : Angle → ℂ) := ∫ z in angles, ⟪u z,v z⟫_ℝ

private lemma quad_angle {u v : Angle → ℂ} (hu : Continuous u) (hv : Continuous v) (a : ℝ) :
    angularNorm (u+a • v) = angularNorm u + 2*a*pairingAngle v u + a^2*angularNorm v := by
  simp only [angularNorm,pairingAngle,← integral_const_mul]
  rw [← integral_add (sq_int hu) (angle_int (by fun_prop)),← integral_add
    (angle_int (by fun_prop)) (angle_int (by fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Pi.add_apply,Pi.smul_apply,norm_add_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_comm]
  ring

private lemma pair_zero {u v : Angle → ℂ} (hu : Continuous u) (i : Fin 3)
    (hz : (∫ z in angles, coord i z • u z) = 0)
    (c : ℂ) (hv : ∀ z ∈ angles, v z = coord i z • c) :
    pairingAngle v u = 0 := by
  have hi : IntegrableOn (fun z => coord i z • u z) angles :=
    angle_int ((coord_cont i).smul hu)
  refine Eq.trans ?_ ((integral_inner (𝕜 := ℝ) (c := c) hi).trans (by rw [hz,inner_zero_right]))
  refine setIntegral_congr_fun angle_compact.measurableSet fun z h => ?_
  rw [hv z h,real_inner_smul_left,real_inner_smul_right]

private lemma affine_zero (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ a + t*b) : b = 0 := by
  by_contra hb
  have H := h ((-1-a)/b)
  rw [div_mul_cancel₀ _ hb] at H
  linarith

/-- The first eigenspace saturates the mean-zero inequality. Applying
it to f + t p for all real t forces the remaining linear term to vanish. -/
private lemma tangent_orthogonal (i : Fin 3) (p : Profile)
    (h : Wave f D) (h0 : MeanZero f) {r : ℝ} (hr : 0 < r) (hz : moment i f r = 0) :
    pairingAngle (evalDir (pGrad i p) r latVec) (evalDir D r latVec) +
    pairingAngle (evalDir (pGrad i p) r lngVec) (evalDir D r lngVec) = 0 := by
  have hp := p_wave i p
  have hm : pairingAngle (evalSphere (pSpatial i p) r) (evalSphere f r) = 0 :=
    pair_zero (val_cont h.value r) i hz (pRay p r)
      (fun _ hz => pSpatial_ray i p (unitVec_norm hz.1 _))
  apply affine_zero ((angularNorm (evalDir D r latVec) + angularNorm (evalDir D r lngVec)
    - 2*angularNorm (evalSphere f r)/r^2)/2)
  intro t
  have hmean : MeanZero (f + t • pSpatial i p) := by
    intro s hs
    simp only [Pi.add_apply,Pi.smul_apply]
    have H1 : IntegrableOn (fun z => f (s • omegaVec z)) angles := angle_int (val_cont h.value s)
    have H2 : IntegrableOn (fun z => t • pSpatial i p (s • omegaVec z)) angles :=
      angle_int ((val_cont hp.value s).const_smul t)
    rw [integral_add H1 H2,integral_smul,h0 s hs,pSpatial_mean i p s hs,smul_zero,add_zero]
  have H := wave_poincare (h.add_scaled hp t) hmean hr 2 (.inl rfl)
  have e (v : Angle → Space) :
      evalDir (D+t • pGrad i p) r v = evalDir D r v + t • evalDir (pGrad i p) r v := rfl
  change 2 * angularNorm (evalSphere f r + t • evalSphere (pSpatial i p) r) ≤ _ at H
  rw [e,e,quad_angle (val_cont h.value r) (val_cont hp.value r),
    quad_angle (dir_cont h.derivative r meridian_cont) (dir_cont hp.derivative r meridian_cont),
    quad_angle (dir_cont h.derivative r lng_cont) (dir_cont hp.derivative r lng_cont),hm] at H
  have he := congrArg (fun x => t^2 * x) (p_equality i p hr)
  field_simp
  linarith

theorem Wave.moment_derivative (h : Wave f D) (i : Fin 3) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (moment i f) (∫ z in angles, coord i z • evalDir D r omegaVec z) r := by
  let K := Icc (r/2) (r+1)
  have hk : K ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  let G := fun s z => coord i z • evalDir D s omegaVec z
  have hw : Continuous omegaVec := unitVec_cont
  have hd := h.derivative
  have hi := coord_cont i
  have hG : Continuous (Function.uncurry G) := by unfold Function.uncurry G evalDir; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := r/2) (b := r+1)).prod angle_compact).exists_bound_of_continuousOn
    hG.continuousOn
  have H (s) : IntegrableOn (fun z => coord i z • f (s • omegaVec z)) angles :=
    angle_int (hi.smul (val_cont h.value s))
  have : IsFiniteMeasure (volume.restrict angles) :=
    ⟨by simpa using angle_compact.measure_lt_top (μ := volume)⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict angles)
    (F := fun s z => coord i z • f (s • omegaVec z)) (F' := G) (bound := fun _ => C) hk
    (Eventually.of_forall fun s => (H s).aestronglyMeasurable) (H r)
    ((hi.smul (dir_cont hd r hw)).aestronglyMeasurable)
    ((ae_restrict_mem angle_compact.measurableSet).mono fun z hz s hs => hC (s,z) ⟨hs,hz⟩)
    (integrable_const _) ?_).2
  filter_upwards [ae_restrict_mem angle_compact.measurableSet] with z hz s hs
  have hs' : 0 < s := by linarith [hs.1]
  have hn : s • omegaVec z ≠ 0 := smul_ne_zero hs'.ne'
    (norm_pos_iff.mp (by rw [show ‖omegaVec z‖ = 1 from unitVec_norm hz.1 _]; norm_num))
  have hray : HasDerivAt (fun t : ℝ => t • omegaVec z) (omegaVec z) s := by
    simpa using (hasDerivAt_id' s).smul_const (omegaVec z)
  exact ((h.diff _ hn).comp_hasDerivAt s hray).const_smul (coord i z)

private lemma energy_add (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (r : ℝ)
    (g : Space → ℂ) (L : Space → Deriv3) (z : Angle) (hz : z ∈ angles) (hr : 0 < r) :
    let F := evalSphere f r z
    let G := evalSphere g r z
    let A := evalDir D r omegaVec z
    let B := evalDir L r omegaVec z
    let x := r • omegaVec z
    energyDensity Z β S τ x (f x + g x) (D x + L x) -
    (energyDensity Z β S τ x (g x) (L x) + energyDensity Z β S τ x (f x) (D x)) =
      (β+r^2) * (⟪B,A⟫_ℝ + (⟪evalDir L r latVec z,evalDir D r latVec z⟫_ℝ +
        ⟪evalDir L r lngVec z,evalDir D r lngVec z⟫_ℝ)) +
      r * (⟪G,A⟫_ℝ + ⟪B,F⟫_ℝ) + (2*(S r-τ)-2*Z*β/r)*⟪G,F⟫_ℝ := by
  rcases z with ⟨t,φ⟩
  have hn : ‖r • unitVec t φ‖ = r := by simp [norm_smul,unitVec_norm hz.1,abs_of_pos hr]
  dsimp only [evalDir,evalSphere,omegaVec,latVec,lngVec,Function.uncurry]
  have hE (M) := frame_energy M hz.1 φ
  simp only [energyDensity_eq,hn,hE]
  simp only [add_apply,map_smul,
    norm_add_sq_real,real_inner_smul_right,inner_add_left,inner_add_right]
  simp only [real_inner_comm (D _ _) (L _ _),real_inner_comm (f _) (g _),
    real_inner_comm (f _) (L _ _)]
  ring

private lemma cross_int {u v : Angle → ℂ} (hu : Continuous u) (hv : Continuous v) :
    IntegrableOn (fun z => ⟪u z,v z⟫_ℝ) angles := angle_int (by fun_prop)

theorem shifted_p_orthogonal (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    (i : Fin 3) (p : Profile) (h : Wave f D) (hm : MeanZero f)
    (hz : ∀ r, 0 < r → moment i (f - pSpatial i p) r = 0) :
    qBetaScreened Z β S f - τ * (∫ x, ‖f x‖^2) =
      (qBetaScreened Z β S (pSpatial i p) - τ * (∫ x, ‖pSpatial i p x‖^2)) +
      (qBetaScreened Z β S (f - pSpatial i p) - τ * ∫ x, ‖(f - pSpatial i p) x‖^2) := by
  let g := f - pSpatial i p
  let L := D - pGrad i p
  have hp := p_wave i p
  have hg : Wave g L := h.sub hp
  obtain ⟨iF,eF⟩ := h.energy_integral Z β hS τ
  obtain ⟨iA,eA⟩ := hg.energy_integral Z β hS τ
  obtain ⟨iP,eP⟩ := hp.energy_integral Z β hS τ
  rw [← eF,← eP,← eA,← sub_eq_zero, ← integral_add iP iA]
  have es := integral_sub iF (iP.add iA)
  simp only [Pi.add_apply] at es
  rw [← es]
  have ep := polar_integral (iF.sub' (iP.add iA))
  simp only [Pi.add_apply] at ep
  rw [ep]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  change 0 < r at hr
  refine (congrArg ((r^2) • ·) ?_).trans (smul_zero _)
  have ht := tangent_orthogonal i p hg (hm.sub (pSpatial_mean i p) h.value hp.value) hr (hz r hr)
  have hd : (∫ z in angles, coord i z • evalDir L r omegaVec z) = 0 :=
    (hg.moment_derivative i hr).unique ((hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hr) hz))
  have hv (z) (hz : z ∈ angles) :
      evalSphere (pSpatial i p) r z = coord i z • pRay p r :=
    pSpatial_ray i p (unitVec_norm hz.1 _)
  have hb (z) (hz : z ∈ angles) :
      evalDir (pGrad i p) r omegaVec z = coord i z • deriv (pRay p) r :=
    p_grad_ray i p hr (unitVec_norm hz.1 _)
  have hc := val_cont hg.value r
  have hL := dir_cont hg.derivative r unitVec_cont
  have hc' := val_cont hp.value r
  have hL' := dir_cont hp.derivative r unitVec_cont
  have h1 := cross_int hL' hL
  have h2 := cross_int (dir_cont hp.derivative r meridian_cont) (dir_cont hg.derivative r meridian_cont)
  have h3 := cross_int (dir_cont hp.derivative r lng_cont) (dir_cont hg.derivative r lng_cont)
  have h4 := cross_int hc' hL
  have h5 := cross_int hL' hc
  have h6 := cross_int hc' hc
  have H := integral_add (((h1.add (h2.add h3)).const_mul (β+r^2)).add
    ((h4.add h5).const_mul r)) (h6.const_mul (2*(S r-τ)-2*Z*β/r))
  simp only [Pi.add_apply] at H
  refine Eq.trans ?_ (H.trans ?_)
  · refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
    have he := energy_add (f := g) (D := L) Z β S τ r (pSpatial i p) (pGrad i p) z hz hr
    dsimp only at he
    rw [show ∀ x, g x + pSpatial i p x = f x from fun x => sub_add_cancel ..,
      show ∀ x, L x + pGrad i p x = D x from fun x => sub_add_cancel ..] at he
    exact he
  have a := integral_add ((h1.add (h2.add h3)).const_mul (β+r^2)) ((h4.add h5).const_mul r)
  have b := integral_add h1 (h2.add h3)
  simp only [Pi.add_apply] at a b
  rw [a,integral_const_mul,integral_const_mul,integral_const_mul,b,integral_add h2 h3,
    integral_add h4 h5]
  have H1 := pair_zero hL i hd _ hb
  have H4 := pair_zero hL i hd _ hv
  have H5 := pair_zero hc i (hz r hr) _ hb
  have H6 := pair_zero hc i (hz r hr) _ hv
  unfold pairingAngle at H1 H4 H5 H6 ht
  rw [H1,H4,H5,H6,ht]
  ring

theorem shifted_add_p (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    (i : Fin 3) (p : Profile) (h : Wave f D) (hm : MeanZero f)
    (hz : ∀ r, 0 < r → moment i f r = 0) :
    qBetaScreened Z β S (f + pSpatial i p) - τ * (∫ x, ‖(f + pSpatial i p) x‖^2) =
      (qBetaScreened Z β S (pSpatial i p) - τ * (∫ x, ‖pSpatial i p x‖^2)) +
      (qBetaScreened Z β S f - τ * ∫ x, ‖f x‖^2) := by
  have hp := p_wave i p
  have ha := h.add_scaled hp 1
  rw [one_smul,one_smul] at ha
  have h0 : MeanZero (f + pSpatial i p) := by
    intro r hr
    have i1 : IntegrableOn (fun z => f (r • omegaVec z)) angles := angle_int (val_cont h.value r)
    have i2 : IntegrableOn (fun z => pSpatial i p (r • omegaVec z)) angles :=
      angle_int (val_cont hp.value r)
    simp only [Pi.add_apply]
    rw [integral_add i1 i2,hm r hr,pSpatial_mean i p r hr,zero_add]
  have H := shifted_p_orthogonal Z β hS τ i p ha h0 (by
    rw [add_sub_cancel_right]
    exact hz)
  rw [add_sub_cancel_right] at H
  exact H

theorem p_pair_orthogonal (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    {i j : Fin 3} (hij : i ≠ j) (p q : Profile) :
    qBetaScreened Z β S (pSpatial j q + pSpatial i p) -
        τ * (∫ x, ‖(pSpatial j q + pSpatial i p) x‖^2) =
      (qBetaScreened Z β S (pSpatial i p) - τ * (∫ x, ‖pSpatial i p x‖^2)) +
      (qBetaScreened Z β S (pSpatial j q) - τ * ∫ x, ‖pSpatial j q x‖^2) :=
  shifted_add_p Z β hS τ i p (p_wave j q) (pSpatial_mean j q) (fun r _ => by
    simp [pSpatial_moment,hij])

def excess (β : ℝ) (f : Space → ℂ) (D : Space → Deriv3) (p : Triple) :=
  (β+p.1^2)/2 * (p.1^2 * (‖evalDir D p.1 latVec p.2‖^2 +
    ‖evalDir D p.1 lngVec p.2‖^2) - 6 * ‖evalSphere f p.1 p.2‖^2)

private lemma excess_int (β : ℝ) (h : Wave f D) :
    Integrable (excess β f D) ((volume.restrict (Ioi 0)).prod (volume.restrict angles)) := by
  have hv := h.value
  have hd := h.derivative
  have hw : Continuous omegaVec := unitVec_cont
  have hl : Continuous latVec := meridian_cont
  have hm := lng_cont
  have hx : Continuous (fun p : Triple => p.1 • omegaVec p.2) :=
    continuous_fst.smul (hw.comp continuous_snd)
  have hg : Continuous (excess β f D) :=
    ((continuous_const.add (continuous_fst.pow 2)).div_const _).mul
      (((continuous_fst.pow 2).mul (((hd.comp hx).clm_apply (hl.comp continuous_snd)).norm.pow 2
      |>.add (((hd.comp hx).clm_apply (hm.comp continuous_snd)).norm.pow 2))).sub
        (continuous_const.mul ((hv.comp hx).norm.pow 2)))
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp
    (h.compact.isCompact.union h.support.isCompact).isBounded
  rw [Measure.prod_restrict]
  let K := Icc (-R) R ×ˢ angles
  have hK : IsCompact K := isCompact_Icc.prod angle_compact
  have hi : IntegrableOn (excess β f D) K (volume.prod volume) :=
    hg.continuousOn.integrableOn_compact hK
  refine hi.integrable_indicator hK.measurableSet |>.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod angle_compact.measurableSet)] with p hp
  by_cases h : p ∈ K
  · exact indicator_of_mem h _
  have hn : ‖omegaVec p.2‖ = 1 := unitVec_norm hp.2.1 _
  have he : p.1 • omegaVec p.2 ∉ tsupport f ∪ tsupport D := by
    intro ha
    exact h ⟨abs_le.mp (by simpa [norm_smul,hn] using hR ha),hp.2⟩
  rw [mem_union,not_or] at he
  simp [indicator_of_notMem h,excess,evalDir,evalSphere,image_eq_zero_of_notMem_tsupport he.1,
    image_eq_zero_of_notMem_tsupport he.2]

private lemma ray_compact (hc : HasCompactSupport f) {w : Space} (hw : ‖w‖ = 1) :
    HasCompactSupport (fun r : ℝ => f (r • w)) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hc.isCompact.isBounded
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) ?_
  intro r hr
  exact image_eq_zero_of_notMem_tsupport fun hm => hr (by simpa [norm_smul,hw] using hR hm)

theorem Wave.ray_deriv (h : Wave f D) {w : Space} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 < r) :
    deriv (fun s : ℝ => f (s • w)) r = D (r • w) w := by
  have hn : r • w ≠ 0 := smul_ne_zero hr.ne' (norm_pos_iff.mp (by rw [hw]; norm_num))
  have hd : HasDerivAt (fun t : ℝ => t • w) w r := by simpa using (hasDerivAt_id' r).smul_const w
  exact ((h.diff _ hn).comp_hasDerivAt r hd).deriv

theorem excess_nonneg {β : ℝ} (hβ : 0 < β) (h : Wave f D) (hm : MeanZero f)
    (hz : ∀ i r, 0 < r → moment i f r = 0) {r : ℝ} (hr : 0 < r) :
    0 ≤ ∫ z in angles, excess β f D (r,z) := by
  have hi := sq_int (dir_cont h.derivative r meridian_cont)
  have hj := sq_int (dir_cont h.derivative r lng_cont)
  have hk := sq_int (val_cont h.value r)
  have he := integral_sub ((hi.add hj).const_mul (r^2)) (hk.const_mul 6)
  simp only [Pi.add_apply] at he
  dsimp only [excess,latVec]
  rw [integral_const_mul,he,integral_const_mul,integral_const_mul,integral_add hi hj]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (wave_poincare h hm hr 6 (.inr ⟨rfl,fun i => hz i r hr⟩)))

theorem angular_lower_two {Z β : ℝ} (hβ : 0 < β) {S : ℝ → ℝ} (hS : Continuous S)
    {τ : ℝ} (h₂ : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 2 τ u)
    (h : Wave f D) (hm : MeanZero f) (hz : ∀ i r, 0 < r → moment i f r = 0) :
    τ * (∫ x, ‖f x‖^2) ≤ qBetaScreened Z β S f := by
  obtain ⟨hi,he⟩ := h.energy_integral Z β hS τ
  rw [← sub_nonneg,← he,(polar_data hi).2]
  have hs := excess_int β h
  have hl : 0 ≤ ∫ p, excess β f D p ∂((volume.restrict (Ioi 0)).prod (volume.restrict angles)) := by
    rw [integral_prod _ hs]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      excess_nonneg hβ h hm hz hr)
  refine hl.trans (sub_nonneg.mp ?_)
  rw [← integral_sub (polar_data hi).1 hs,integral_prod_symm _ ((polar_data hi).1.sub' hs)]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem angle_compact.measurableSet] with z hz
  have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  have H := h₂ (rayTest hβ _ (h.ray _ hw) (ray_compact h.compact hw))
  rw [radialForm_eq_rayEnergy hβ Z hS] at H
  refine H.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)
  change 0 < r at hr
  have hn : ‖r • omegaVec z‖ = r := by simp [norm_smul,hw,abs_of_pos hr]
  rw [polarPull,smul_eq_mul,energyDensity_eq,hn,frame_energy _ hz.1 z.2]
  simp only [rayEnergy,rayKinetic,h.ray_deriv hw hr,map_smul,real_inner_smul_right,
    excess,evalSphere,evalDir,Nat.cast_ofNat]
  dsimp only [latVec,lngVec,omegaVec,Function.uncurry]
  field_simp
  ring

def pPart (i : Fin 3) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :=
  pSpatial i (pProject i hf hc)

def highPart (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :=
  angPart f - pPart 0 hf hc - pPart 1 hf hc - pPart 2 hf hc

theorem sp_decomposition (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f = radialPart f + ∑ i, pPart i hf hc + highPart hf hc := by
  simp only [highPart,show angPart f = f - radialPart f from rfl,
    Fin.sum_univ_three]
  abel

private lemma projected_moment (i j : Fin 3) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (r : ℝ) :
    moment i (pPart j hf hc) r = if i = j then moment i f r else 0 := by
  rw [pPart,pSpatial_moment,pProject_ray]
  split_ifs with e
  · subst j
    rw [pAvg,smul_smul,mul_inv_cancel₀ pWeight_pos.ne',one_smul]
  rw [zero_smul]

private lemma angular_moment (i : Fin 3) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    moment i (angPart f) r = moment i f r := by
  have hr : Continuous (radialPart f) := (sphereAvg_smooth hf).continuous.comp continuous_norm
  change moment i (f-radialPart f) r = _
  rw [moment_sub i hf.continuous hr]
  have h : moment i (radialPart f) r = 0 := by
    refine Eq.trans ?_ ((integral_smul_const (μ := volume.restrict angles)
      (coord i) (sphereAvg f |r|)).trans (by rw [coord_zero,zero_smul]))
    refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
    have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
    simp only [radialPart,norm_smul,hw,mul_one,Real.norm_eq_abs]
  rw [h,sub_zero]

theorem highPart_data (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∃ D, Wave (highPart hf hc) D) ∧ MeanZero (highPart hf hc) ∧
      ∀ i r, moment i (highPart hf hc) r = 0 := by
  have a := wave_angular hf hc
  have hp (i) : Wave (pPart i hf hc) (pGrad i (pProject i hf hc)) := p_wave i _
  have ha : MeanZero (angPart f) := fun r hr => angular_zero hf.continuous hr
  have h (i) : MeanZero (pPart i hf hc) := pSpatial_mean i _
  have b := a.sub (hp 0)
  have c := b.sub (hp 1)
  have hb := ha.sub (h 0) a.value (hp 0).value
  have hc' := hb.sub (h 1) b.value (hp 1).value
  refine ⟨⟨_,c.sub (hp 2)⟩,hc'.sub (h 2) c.value (hp 2).value,fun i r => ?_⟩
  rw [highPart,moment_sub i c.value (hp 2).value,moment_sub i b.value (hp 1).value,
    moment_sub i a.value (hp 0).value,angular_moment i hf]
  fin_cases i <;> simp [projected_moment]

def shifted (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ) :=
  qBetaScreened Z β S f - τ * (∫ x, ‖f x‖^2)

theorem sp_shifted (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    shifted Z β S τ f = shifted Z β S τ (radialPart f) +
      (∑ i, shifted Z β S τ (pPart i hf hc)) + shifted Z β S τ (highPart hf hc) := by
  have a := wave_angular hf hc
  have hp (i) : Wave (pPart i hf hc) (pGrad i (pProject i hf hc)) := p_wave i _
  have ha : MeanZero (angPart f) := fun _ hr => angular_zero hf.continuous hr
  have h (i) : MeanZero (pPart i hf hc) := pSpatial_mean i _
  have b := a.sub (hp 0)
  have c := b.sub (hp 1)
  have hb := ha.sub (h 0) a.value (hp 0).value
  have hc' := hb.sub (h 1) b.value (hp 1).value
  have h0 : ∀ r, 0 < r → moment 0 (angPart f - pPart 0 hf hc) r = 0 := by
    intro r _
    rw [moment_sub _ a.value (hp 0).value,angular_moment _ hf]
    simp [projected_moment]
  have h1 : ∀ r, 0 < r → moment 1 (angPart f - pPart 0 hf hc - pPart 1 hf hc) r = 0 := by
    intro r _
    rw [moment_sub _ b.value (hp 1).value,moment_sub _ a.value (hp 0).value,angular_moment _ hf]
    simp [projected_moment]
  have h2 : ∀ r, 0 < r → moment 2 (highPart hf hc) r = 0 :=
    fun r _ => (highPart_data hf hc).2.2 2 r
  have e0 := shifted_p_orthogonal Z β hS τ 0 (pProject 0 hf hc) a ha h0
  have e1 := shifted_p_orthogonal Z β hS τ 1 (pProject 1 hf hc) b hb h1
  have e2 := shifted_p_orthogonal Z β hS τ 2 (pProject 2 hf hc) c hc' h2
  simp only [Fin.sum_univ_three,shifted,highPart,pPart,
    qBetaScreened_orthogonal Z β hS hf hc,mass_orthogonal hf hc]
  unfold pPart at e1 e2
  linarith

theorem sp_q_orthogonal (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    qBetaScreened Z β S f = qBetaScreened Z β S (radialPart f) +
      (∑ i, qBetaScreened Z β S (pPart i hf hc)) + qBetaScreened Z β S (highPart hf hc) := by
  simpa [shifted] using sp_shifted Z β hS 0 hf hc

theorem sp_mass_orthogonal (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖f x‖^2) = (∫ x, ‖radialPart f x‖^2) +
      (∑ i, ∫ x, ‖pPart i hf hc x‖^2) + ∫ x, ‖highPart hf hc x‖^2 := by
  have h : Continuous (fun _ : ℝ => (0:ℝ)) := continuous_const
  have H := sp_shifted 0 1 h 1 hf hc
  simp only [shifted,one_mul,Finset.sum_sub_distrib,sp_q_orthogonal 0 1 h hf hc] at H
  linarith

theorem sp_lower {Z β : ℝ} (hβ : 0 < β) {S : ℝ → ℝ} (hS : Continuous S)
    {τ : ℝ} (h₂ : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 2 τ u)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    shifted Z β S τ (radialPart f) + (∑ i, shifted Z β S τ (pPart i hf hc)) ≤ shifted Z β S τ f := by
  obtain ⟨⟨_,h⟩,hm,hz⟩ := highPart_data hf hc
  rw [sp_shifted Z β hS τ hf hc]
  exact le_add_of_nonneg_right (sub_nonneg.mpr
    (angular_lower_two hβ hS h₂ h hm (fun i r _ => hz i r)))

end Angular

/-- Scalar negative index with the argument order used by ChannelBounds. -/
def screenedIndex (Z : ℝ) (S : ℝ → ℝ) (β : ℝ) (ell : ℕ) (τ : ℝ) : ℕ∞ :=
  negIndexComplex (radialFormComplex Z β S ell τ)

namespace MultiLevel
open SecondPeriod (ChannelBounds OccupationBounds occupationLower)

def deficit (θ : ℝ) (levels : List ℚ) := (levels.map (fun τ => (τ:ℝ)-θ)).sum

def offset (θ : ℝ) (levels : List ℚ) (i : ℕ) :=
  if h : i < levels.length then (levels[i]:ℝ)-θ else 0

variable {index : ℝ → ℕ → ℝ → ℕ∞} {β θ : ℚ} {ell : ℕ} {levels : List ℚ}

private theorem offset_nonpos (hb : ChannelBounds index β θ ell levels) (i : ℕ) :
    offset θ levels i ≤ 0 := by
  unfold offset
  split
  · rename_i h
    exact sub_nonpos.mpr (Rat.cast_le.mpr (hb.2.2.2 _ (List.getElem_mem h)).le)
  exact le_rfl

private theorem offset_sum (hb : ChannelBounds index β θ ell levels) (d : ℕ) :
    deficit θ levels ≤ ∑ i : Fin d, offset θ levels i := by
  have he : deficit θ levels = ∑ i ∈ Finset.range levels.length, offset θ levels i := by
    rw [← Fin.sum_univ_eq_sum_range]
    clear hb
    induction levels with
    | nil => simp [deficit]
    | cons a l ih =>
      rw [List.length_cons,Fin.sum_univ_succ]
      have hs (i : Fin l.length) : offset θ (a::l) i.succ.val = offset θ l i.val := by
        simp [offset,i.isLt]
      simp_rw [hs]
      rw [← ih]
      simp [deficit,offset]
  rw [he, Fin.sum_univ_eq_sum_range (offset θ levels)]
  rcases le_total d levels.length with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonpos (Finset.range_mono h)
      (fun i _ _ => offset_nonpos hb i)
  refine le_of_eq (Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_)
  simp only [Finset.mem_range] at hi
  simp [offset,hi]

private theorem at_offset (hb : ChannelBounds index β θ ell levels) (i : ℕ) :
    index β ell (θ + offset θ levels i) ≤ i := by
  unfold offset
  split
  · rename_i h
    have hi : i < (levels.zipIdx).length := by simpa
    have H := hb.1 _ (List.getElem_mem hi)
    rw [List.getElem_zipIdx] at H
    simpa using H
  rename_i h
  rw [add_zero]
  exact hb.2.1.trans (by exact_mod_cast le_of_not_gt h)

section Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : E →ₗ[ℂ] E} {d : ℕ} {B : OrthonormalBasis (Fin d) ℂ E} {ev : Fin d → ℝ}
  {Q : RadialTestComplex → ℝ} {R : E →ₗ[ℂ] RadialTestComplex}

private theorem spectral_diagonal (hB : ∀ i, T (B i) = (ev i : ℂ) • B i) (x : E) :
    (⟪x,T x⟫_ℂ).re = ∑ i, ev i * ‖⟪B i,x⟫_ℂ‖^2 := by
  have he : T x = ∑ i, ⟪B i,x⟫_ℂ • ((ev i : ℂ) • B i) := by
    nth_rw 1 [← B.sum_repr' x]
    simp only [map_sum,map_smul,hB]
  rw [he,inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right,inner_smul_right,← inner_conj_symm x (B i),
    mul_left_comm, RCLike.mul_conj]
  change ((ev i : ℂ) * (‖⟪B i,x⟫_ℂ‖ : ℂ)^2).re = _
  simp [← Complex.ofReal_pow]

/-- Finite-dimensional min-max in increasing eigenvalue order. -/
theorem eigen_bound (hB : ∀ i, T (B i) = (ev i : ℂ) • B i)
    (hm : Monotone ev) (i : Fin d) {w t : ℝ} (hw : 0 < w)
    (hQ : negIndexComplex Q ≤ (i.val : ℕ∞))
    (hR : ∀ x, w * Q (R x) = (⟪x,T x⟫_ℂ).re - t*‖x‖^2) :
    t ≤ ev i := by
  classical
  by_contra! hlt
  let j : Fin (i.val+1) → Fin d := Fin.castLE i.isLt
  have hj : Function.Injective j := Fin.castLE_injective _
  let P : (Fin (i.val+1) → ℂ) →ₗ[ℂ] E :=
    { toFun := fun x => ∑ k, x k • B (j k)
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  have hP : Function.Injective P := by
    intro x y h
    funext k
    have he (z) : ⟪B (j k),P z⟫_ℂ = z k :=
      (B.orthonormal.comp j hj).inner_right_sum z (Finset.mem_univ k)
    rw [← he x,h,he y]
  have hneg (x) (hx : x ≠ 0) : Q (R (P x)) < 0 := by
    apply neg_of_mul_neg_right _ hw.le
    rw [hR,sub_neg,spectral_diagonal hB]
    refine lt_of_le_of_lt (b := ev i * ‖P x‖^2) ?_
      (mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (norm_pos_iff.mpr
        (fun h => hx (hP (h.trans (map_zero P).symm))))))
    rw [← B.sum_sq_norm_inner_right (P x),Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases le_or_gt k i with hki | hki
    · exact mul_le_mul_of_nonneg_right (hm hki) (sq_nonneg _)
    have hz : ⟪B k,P x⟫_ℂ = 0 := by
      have hne (l) : k ≠ j l := (lt_of_le_of_lt
        (show j l ≤ i from Nat.le_of_lt_succ l.isLt) hki).ne'
      change ⟪B k,∑ l, x l • B (j l)⟫_ℂ = 0
      simp only [inner_sum,inner_smul_right,B.orthonormal.inner_eq_zero (hne _),
        mul_zero,Finset.sum_const_zero]
    simp [hz]
  have hz := hR 0
  simp only [map_zero,inner_zero_left,Complex.zero_re,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left hw.ne'
  let A := R.comp P
  have ha : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    exact (hneg x hn).ne ((congrArg Q hx).trans h0)
  have hn : ∀ x : LinearMap.range A, x ≠ 0 → Q x.val < 0 := by
    rintro ⟨_,x,rfl⟩ hx
    apply hneg
    rintro rfl
    exact hx (Subtype.ext (map_zero A))
  have he : (Module.finrank ℂ (LinearMap.range A) : ℕ∞) ≤ negIndexComplex Q :=
    le_iSup_of_le (LinearMap.range A) (le_iSup_of_le (inferInstance :
      FiniteDimensional ℂ (LinearMap.range A)) (le_iSup_of_le hn le_rfl))
  rw [LinearMap.finrank_range_of_inj ha,Module.finrank_pi,Fintype.card_fin] at he
  exact (Nat.not_succ_le_self i.val) (by exact_mod_cast he.trans hQ)

theorem finite_occupation [FiniteDimensional ℂ E] (hT : T.IsSymmetric)
    {μ w : ℝ} (hμ : 0 ≤ μ) (hw : 0 < w)
    (hb : ChannelBounds index β θ ell levels)
    (Q : ℝ → RadialTestComplex → ℝ)
    (hQ : ∀ t, negIndexComplex (Q t) ≤ index β ell t)
    (hR : ∀ t x, w * Q t (R x) = (⟪x,T x⟫_ℂ).re - t*‖x‖^2)
    {ι : Type} (s : Finset ι) (f : ι → E)
    (hp : ∀ e : E, ‖e‖ = 1 → ∑ m ∈ s, ‖⟪e,f m⟫_ℂ‖^2 ≤ μ) :
    deficit θ levels * μ ≤ ∑ m ∈ s, ((⟪f m,T (f m)⟫_ℂ).re - θ*‖f m‖^2) := by
  classical
  generalize hd : Module.finrank ℂ E = d
  let b := (hT.eigenvectorBasis hd).reindex Fin.revPerm.symm
  let l := fun i => hT.eigenvalues hd (Fin.revPerm i)
  have he (i) : T (b i) = (l i : ℂ) • b i := by
    simp only [b,l,OrthonormalBasis.reindex_apply, Equiv.symm_symm,hT.apply_eigenvectorBasis]
    rfl
  have hmono : Monotone l :=
    fun _ _ hij => hT.eigenvalues_antitone hd (Fin.rev_le_rev.mpr hij)
  have hl (i : Fin d) : θ + offset θ levels i.val ≤ l i :=
    eigen_bound he hmono i hw ((hQ _).trans (at_offset hb i.val)) (hR _)
  have hx (x : E) : (∑ i, offset θ levels i.val * ‖⟪b i,x⟫_ℂ‖^2) ≤
      (⟪x,T x⟫_ℂ).re - θ*‖x‖^2 := by
    rw [spectral_diagonal he,← b.sum_sq_norm_inner_right x,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hl i]) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right (offset_sum hb d) hμ)
    (le_trans ?_ (Finset.sum_le_sum fun m _ => hx (f m)))
  rw [Finset.sum_mul,Finset.sum_comm (s := s)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonpos_left (hp (b i) (b.orthonormal.norm_eq_one _)) (offset_nonpos hb _)

end Spectral

open Occupation
open OAI.Coulomb (inner_toLp_complex norm_toLp_sq_complex integrable_star_mul)
open scoped ComplexConjugate

def rays : Submodule ℂ (ℝ → ℂ) where
  carrier := {p | ContDiff ℝ ∞ p ∧ HasCompactSupport p}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' := by
    rintro p q ⟨hp,hc⟩ ⟨hq,hd⟩
    exact ⟨hp.add hq,hc.add hd⟩
  smul_mem' := by
    rintro a p ⟨hp,hc⟩
    exact ⟨hp.const_smul a,hc.comp_left (g := (a • ·)) (smul_zero a)⟩

abbrev Ray := ↥rays

def rayMap {b : ℝ} (hb : 0 < b) : Ray →ₗ[ℂ] RadialTestComplex where
  toFun p := Angular.rayTest hb p.val p.property.1 p.property.2
  map_add' p q := Subtype.ext (funext fun r => smul_add _ (p.val r) (q.val r))
  map_smul' a p := Subtype.ext (funext fun r => smul_comm _ a (p.val r))

section Pairing
variable {S : ℝ → ℝ}

private def densityPair (ell : ℕ) (Z β : ℝ) (S : ℝ → ℝ) (p q : Ray) (r : ℝ) : ℂ :=
  (r^2*(β+r^2)/2 : ℝ) • ⟪deriv p.val r,deriv q.val r⟫_ℂ +
  (r^3/2 : ℝ) • (⟪deriv p.val r,q.val r⟫_ℂ + ⟪p.val r,deriv q.val r⟫_ℂ) +
  (r^2*S r-Z*β*r + ell*((ell:ℝ)+1)/2*(β+r^2)) • ⟪p.val r,q.val r⟫_ℂ

private theorem pair_int (ell : ℕ) (Z β : ℝ) (hS : Continuous S) (p q : Ray) :
    IntegrableOn (densityPair ell Z β S p q) (Set.Ioi 0) := by
  apply Integrable.integrableOn
  apply Continuous.integrable_of_hasCompactSupport
  · have h1 := p.property.1.continuous
    have h2 := q.property.1.continuous
    have h3 := p.property.1.continuous_deriv (by simp)
    have h4 := q.property.1.continuous_deriv (by simp)
    unfold densityPair
    fun_prop
  refine HasCompactSupport.intro (p.property.2.isCompact.union
    p.property.2.deriv.isCompact) ?_
  intro x hx
  rw [Set.mem_union,not_or] at hx
  simp [densityPair,image_eq_zero_of_notMem_tsupport hx.1,
    image_eq_zero_of_notMem_tsupport hx.2]

private def pairing (ell : ℕ) (w : ℝ) (Z β : ℝ) (S : ℝ → ℝ) (p q : Ray) : ℂ :=
  w • ∫ r in Set.Ioi 0, densityPair ell Z β S p q r

private theorem pairing_conj (ell : ℕ) (w : ℝ) (Z β : ℝ) (S : ℝ → ℝ) (p q : Ray) :
    conj (pairing ell w Z β S p q) = pairing ell w Z β S q p := by
  simp only [pairing,Complex.real_smul,map_mul,Complex.conj_ofReal,← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [densityPair,Complex.real_smul,map_add,map_mul,Complex.conj_ofReal,
    inner_conj_symm,add_comm]

private theorem pairing_add (ell : ℕ) (w : ℝ) (Z β : ℝ) (hS : Continuous S) (p q u : Ray) :
    pairing ell w Z β S p (q+u) = pairing ell w Z β S p q + pairing ell w Z β S p u := by
  unfold pairing
  rw [← smul_add,← integral_add (pair_int ell Z β hS p q) (pair_int ell Z β hS p u)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [densityPair,Submodule.coe_add,Pi.add_apply,deriv_add
    (q.property.1.differentiable (by simp) r) (u.property.1.differentiable (by simp) r),
    inner_add_right,smul_add]
  abel

private theorem pairing_smul (ell : ℕ) (w : ℝ) (Z β : ℝ) (S : ℝ → ℝ) (p q : Ray) (a : ℂ) :
    pairing ell w Z β S p (a • q) = a • pairing ell w Z β S p q := by
  unfold pairing
  rw [smul_comm a,← integral_smul (𝕜 := ℂ) a]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [densityPair,Submodule.coe_smul_of_tower,Pi.smul_apply,deriv_const_smul a
    (q.property.1.differentiable (by simp) r),inner_smul_right]
  simp only [Complex.real_smul,smul_eq_mul]
  ring

private theorem pairing_diag (ell : ℕ) (w : ℝ) (Z : ℝ) {β : ℝ} (hβ : 0 < β) (hS : Continuous S)
    (p : Ray) : (pairing ell w Z β S p p).re =
      w * radialFormComplex Z β S ell 0 (rayMap hβ p) := by
  change _ = w * radialFormComplex Z β S ell 0 (Angular.rayTest hβ p.val p.property.1 p.property.2)
  rw [Angular.radialForm_eq_rayEnergy hβ Z hS,pairing,Complex.real_smul,Complex.re_ofReal_mul,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm (pair_int ell Z β hS p p)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have h (u v : ℂ) : (⟪u,v⟫_ℂ).re = ⟪u,v⟫_ℝ := (real_inner_eq_re_inner ℂ u v).symm
  simp only [Complex.reCLM_apply,densityPair,Complex.real_smul,Complex.add_re,Complex.re_ofReal_mul,h,
    real_inner_self_eq_norm_sq,real_inner_comm (deriv p.val r) (p.val r),
    Angular.rayEnergy,Angular.rayKinetic]
  ring

private theorem riesz_operator (ell : ℕ) (w : ℝ) (Z β : ℝ) (hS : Continuous S) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (j : W →ₗ[ℂ] Ray)
    [FiniteDimensional ℂ W] :
    ∃ T : W →ₗ[ℂ] W, T.IsSymmetric ∧ ∀ p q : W, ⟪T p,q⟫_ℂ = pairing ell w Z β S (j p) (j q) := by
  classical
  let B (p : W) : W →ₗ[ℂ] ℂ :=
    { toFun := fun q => pairing ell w Z β S (j p) (j q)
      map_add' := fun q u => by simp only [map_add,pairing_add ell w Z β hS]
      map_smul' := fun a q => by simp only [map_smul, RingHom.id_apply,pairing_smul] }
  let functional (p : W) : StrongDual ℂ W := by exact (B p).toContinuousLinearMap
  let A (p : W) := (InnerProductSpace.toDual ℂ W).symm (functional p)
  have hA (p q : W) : ⟪A p,q⟫_ℂ = pairing ell w Z β S (j p) (j q) :=
    by unfold A; rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hB (p q : W) : ⟪p,A q⟫_ℂ = pairing ell w Z β S (j p) (j q) := by
    rw [← inner_conj_symm, hA, pairing_conj]
  let T : W →ₗ[ℂ] W :=
    { toFun := A
      map_add' := fun q u => ext_inner_left ℂ fun p => by
        simp only [inner_add_right,hB,map_add]
        exact pairing_add ell w Z β hS (j p) (j q) (j u)
      map_smul' := fun a q => ext_inner_left ℂ fun p => by
        simp only [RingHom.id_apply,inner_smul_right,hB,map_smul]
        exact pairing_smul ell w Z β S (j p) (j q) a }
  exact ⟨T,fun p q => (hA p q).trans (hB p q).symm,hA⟩

end Pairing
variable {S : ℝ → ℝ} {Z : ℝ} {ι : Type} {n N : ℕ} {u : FormVector (n+1)}

theorem projected_occupation (hβ : 0 < (β:ℝ)) (hS : Continuous S)
    (hb : ChannelBounds (screenedIndex Z S) β θ ell levels)
    {μ w : ℝ} (hμ : 0 ≤ μ) (hw : 0 < w)
    (A : Profile →ₗ[ℂ] OneL2) (ha : Function.Injective A)
    (F : Profile → Space → ℂ) (J : Profile →ₗ[ℂ] Ray)
    (hF : ∀ p, ‖A p‖^2 = ∫ x, ‖F p x‖^2)
    (hid : ∀ t p, w * radialFormComplex Z β S ell t (rayMap hβ (J p)) =
      Angular.shifted Z β S t (F p))
    (s : Finset ι) (v : ι → Profile)
    (hp : ∀ p, ‖A p‖ = 1 → ∑ m ∈ s, ‖⟪A p,A (v m)⟫_ℂ‖^2 ≤ μ) :
    deficit θ levels * μ ≤ ∑ m ∈ s, Angular.shifted Z β S θ (F (v m)) := by
  classical
  obtain ⟨Y,hY⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  have hy (p) : Y (A p) = p := DFunLike.congr_fun hY p
  let W := Submodule.span ℂ (Set.range fun m : s => A (v m.val))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hw' : W ≤ LinearMap.range A :=
    Submodule.span_le.mpr (by rintro _ ⟨m,rfl⟩; exact ⟨_,rfl⟩)
  have hA (x : W) : A (Y x.val) = x.val := by
    obtain ⟨p,hp⟩ := hw' x.property
    rw [← hp,hy]
  let j := J.comp (Y.comp W.subtype)
  let R := (rayMap hβ).comp j
  obtain ⟨T,hT,hB⟩ := riesz_operator ell w Z β hS j
  have he (x : W) : (⟪x,T x⟫_ℂ).re = qBetaScreened Z β S (F (Y x.val)) := by
    rw [← hT x x,hB,pairing_diag ell w Z hβ hS]
    change w * radialFormComplex Z β S ell 0 (rayMap hβ (J (Y x.val))) = _
    rw [hid,Angular.shifted,zero_mul,sub_zero]
  have hn (x : W) : ‖x‖^2 = ∫ y, ‖F (Y x.val) y‖^2 := by
    rw [← hF,hA]
    rfl
  have hR (t) (x : W) : w * radialFormComplex Z β S ell t (R x) =
      (⟪x,T x⟫_ℂ).re - t*‖x‖^2 := by
    rw [he,hn]
    exact hid t _
  let g (m : ι) : W := if h : m ∈ s then
    ⟨A (v m),Submodule.subset_span ⟨⟨m,h⟩,rfl⟩⟩ else 0
  have hg (m) (hm : m ∈ s) : (g m).val = A (v m) := by simp [g,hm]
  have hp' (x : W) (hx : ‖x‖ = 1) : ∑ m ∈ s, ‖⟪x,g m⟫_ℂ‖^2 ≤ μ := by
    refine le_trans (le_of_eq ?_) (hp (Y x.val) (by rw [hA]; exact hx))
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hA,← hg m hm]
    rfl
  refine (finite_occupation hT hμ hw hb (radialFormComplex Z β S ell)
    (fun _ => le_rfl) hR s g hp').trans_eq ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [he,hn,hg m hm,hy]
  rfl

def sRay : Profile →ₗ[ℂ] Ray where
  toFun p := ⟨p.val,p.property.1,p.property.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cartesianRay : Profile →ₗ[ℂ] Ray where
  toFun p := ⟨Angular.pRay p,Angular.pRay_smooth p,Angular.pRay_compact p⟩
  map_add' p q := Subtype.ext (funext fun r => smul_add r (p.val r) (q.val r))
  map_smul' a p := Subtype.ext (funext fun r => smul_comm r a (p.val r))

theorem p_mem (i : Fin 3) (p : Profile) : MemLp (Angular.pSpatial i p) 2 volume :=
  (Angular.p_wave i p).value.memLp_of_hasCompactSupport (Angular.p_wave i p).compact

def pEmbed (i : Fin 3) : Profile →ₗ[ℂ] OneL2 where
  toFun p := (p_mem i p).toLp (Angular.pSpatial i p)
  map_add' p q := by
    have h : Angular.pSpatial i (p+q) = Angular.pSpatial i p + Angular.pSpatial i q :=
      funext fun x => smul_add (x i) (p.val ‖x‖) (q.val ‖x‖)
    apply Lp.ext
    refine (p_mem i (p+q)).coeFn_toLp.trans ?_
    rw [h]
    exact ((p_mem i p).coeFn_toLp.add (p_mem i q).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' a p := by
    have h : Angular.pSpatial i (a • p) = a • Angular.pSpatial i p :=
      funext fun x => smul_comm (x i) a (p.val ‖x‖)
    apply Lp.ext
    refine (p_mem i (a • p)).coeFn_toLp.trans ?_
    rw [h]
    exact ((p_mem i p).coeFn_toLp.const_smul a).symm.trans (Lp.coeFn_smul _ _).symm

theorem p_injective (i : Fin 3) : Function.Injective (pEmbed i) := by
  intro p q he
  have ha : Angular.pSpatial i p =ᵐ[volume] Angular.pSpatial i q :=
    (p_mem i p).coeFn_toLp.symm.trans ((show pEmbed i p =ᵐ[volume] pEmbed i q by rw [he]).trans
      (p_mem i q).coeFn_toLp)
  have hv := ((Angular.p_wave i p).value.ae_eq_iff_eq (μ := volume) (Angular.p_wave i q).value).mp ha
  have hh : Angular.pRay p = Angular.pRay q := by
    funext r
    have hw : ‖spaceDirections i‖ = 1 := by simp [spaceDirections]
    have h := congrFun hv (r • spaceDirections i)
    rw [Angular.pSpatial_ray i p hw,Angular.pSpatial_ray i q hw] at h
    simpa [spaceDirections] using h
  apply Subtype.ext
  apply (p.property.1.continuous.ae_eq_iff_eq (μ := volume) q.property.1.continuous).mp
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by rw [ae_iff]; simp] with r hr
  exact smul_right_injective ℂ hr (congrFun hh r)

theorem p_mass (i : Fin 3) (p : Profile) : ‖pEmbed i p‖^2 = ∫ x, ‖Angular.pSpatial i p x‖^2 :=
  norm_toLp_sq_complex (p_mem i p)

theorem p_project_pair (i : Fin 3) (p : Profile) {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ⟪pEmbed i p,pEmbed i (Angular.pProject i hf hc)⟫_ℂ =
      ∫ x, star (Angular.pSpatial i p x) * f x := by
  let P := Angular.pProject i hf hc
  have hm := hf.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
  refine (inner_toLp_complex (p_mem i p) (p_mem i P)).trans ?_
  rw [Angular.polar_integral (integrable_star_mul (p_mem i p) (p_mem i P)),
    Angular.polar_integral (integrable_star_mul (p_mem i p) hm)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have h (g : Space → ℂ) :
      (∫ z in Angular.angles, star (Angular.pSpatial i p (r • Angular.omegaVec z)) *
        g (r • Angular.omegaVec z)) = star (Angular.pRay p r) * Angular.moment i g r := by
    rw [Angular.moment,← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz => ?_
    rw [Angular.pSpatial_ray i p (show ‖Angular.omegaVec z‖ = 1 from Angular.unitVec_norm hz.1 _)]
    simp only [Angular.coord,Complex.real_smul,map_mul,Complex.star_def,Complex.conj_ofReal]
    ring
  rw [h,h,Angular.pSpatial_moment]
  simp only [↓reduceIte]
  rw [show Angular.pRay P = _ from
    Angular.pProject_ray i hf hc,Angular.pAvg,smul_smul,mul_inv_cancel₀ Angular.pWeight_pos.ne',one_smul]

private lemma joint_mem {f : Spins N → Configuration N → ℂ} (h : ∀ s, MemLp (f s) 2)
    (hc : ∀ s, Continuous (f s)) : MemLp (joint f) 2 (sitesMeasure N) := by
  have hm : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_right fun s => (hc s).measurable
  have hL : MemLp (Function.uncurry f) 2 (Measure.count.prod volume) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    apply (integrable_prod_iff (hm.aestronglyMeasurable.norm.pow 2)).mpr
    exact ⟨Measure.ae_count_iff.mpr fun s => (h s).norm.integrable_sq,
      integrable_count_iff.mpr Summable.of_finite⟩
  exact hL.comp_measurePreserving (splitSite_mp N)

private lemma chopped_mem {u : FormVector (n+1)} (hu : SobolevFermion u)
    (hc : ∀ s, Continuous (u.value s)) (i : Fin (n+1)) :
    MemLp (chopped i u) 2 (siteMeasure.prod (sitesMeasure n)) :=
  (joint_mem hu.1 hc).comp_measurePreserving (splitParticle_mp i).symm

private theorem site_pair {f g : Site → ℂ} (hf : MemLp f 2 siteMeasure)
    (hg : MemLp g 2 siteMeasure) :
    (∑ s, ∫ x, star (f (s,x)) * g (s,x)) = ∫ z, star (f z) * g z ∂siteMeasure := by
  rw [integral_prod _ (integrable_star_mul hf hg),integral_count]

open Angular (pSpatial)

private def oneSpin (j : Fin 3) (p : Profile) (σ : Fin 2) (z : Site) : ℂ :=
  if z.1 = σ then pSpatial j p z.2 else 0

private lemma spin_mem (j : Fin 3) (p : Profile) (σ : Fin 2) : MemLp (oneSpin j p σ) 2 siteMeasure := by
  have hv : Continuous (pSpatial j p) := (Angular.p_wave j p).value
  have hc (s : Fin 2) : Continuous (fun x => oneSpin j p σ (s,x)) := by
    by_cases h : s = σ <;> simp [oneSpin,h,hv,continuous_const]
  have hm : Measurable (oneSpin j p σ) := measurable_from_prod_countable_right fun s =>
    (hc s).measurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hm.aestronglyMeasurable.norm.pow 2)).mpr
  refine ⟨Measure.ae_count_iff.mpr fun s => ?_,integrable_count_iff.mpr Summable.of_finite⟩
  by_cases h : s = σ
  · simpa only [oneSpin, h,ite_true,Pi.pow_apply] using (p_mem j p).norm.integrable_sq
  simp [oneSpin,h]

private lemma spin_norm (j : Fin 3) (p : Profile) (σ : Fin 2) :
    (∫ z, ‖oneSpin j p σ z‖^2 ∂siteMeasure) = ‖pEmbed j p‖^2 := by
  rw [integral_prod _ (spin_mem j p σ).norm.integrable_sq,integral_count,p_mass,
    Finset.sum_eq_single σ]
  · simp [oneSpin]
  · intro s _ hs
    simp [oneSpin,hs]
  simp

theorem p_spin_bound (j : Fin 3) {u : FormVector (n+1)} (hu : SobolevFermion u)
    (hc : ∀ s, Continuous (u.value s)) (i : Fin (n+1))
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι) (σ : Fin 2)
    (p : Profile) (hp : ‖pEmbed j p‖ = 1) :
    ∑ m ∈ s, ‖∫ x, star (pSpatial j p x) * slice i u (e m) (σ,x)‖^2 ≤
      formMass u / ((n+1 : ℕ) : ℝ) := by
  refine le_trans (le_of_eq ?_) (finite_slice_pauli hu hc i he s (spin_mem j p σ)
    (by rw [spin_norm,hp,one_pow]))
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold slice
  rw [← site_pair (spin_mem j p σ)
    (OAI.Coulomb.fiberContract_memLp (Lp.memLp (e m)) (chopped_mem hu hc i)),
    Finset.sum_eq_single σ]
  · simp [oneSpin]
  · intro s _ hs
    simp [oneSpin,hs]
  simp

variable {s p : List ℚ}

theorem finite_spin (hβ : 0 < (β:ℝ)) (hS : Continuous S)
    (hs : ChannelBounds (screenedIndex Z S) β θ 0 s)
    (hp : ChannelBounds (screenedIndex Z S) β θ 1 p)
    (h₂ : ∀ v, 0 ≤ radialFormComplex Z β S 2 θ v)
    (h : SmoothState u) (i : Fin (n+1)) (σ : Fin 2)
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (t : Finset ι) :
    θ * (∑ m ∈ t, ∫ x, ‖sliceFn i u.value (e m) σ x‖^2) +
      (deficit θ s + 3 * deficit θ p) * (formMass u / ((n+1 : ℕ) : ℝ)) ≤
      ∑ m ∈ t, qBetaScreened Z β S (sliceFn i u.value (e m) σ) := by
  let f := fun m => sliceFn i u.value (e m) σ
  have H (m) := h.slice_regular i (e m) σ
  let μ := formMass u / ((n+1 : ℕ) : ℝ)
  have hμ : 0 ≤ μ := div_nonneg (formMass_nonneg u) (by positivity)
  have h0 : deficit θ s * μ ≤ ∑ m ∈ t, Angular.shifted Z β S θ (Angular.radialPart (f m)) := by
    refine projected_occupation hβ hS hs hμ (show 0 < 4*Real.pi by positivity)
      embed embed_injective spatial sRay profile_mass (fun τ q =>
        Angular.radial_identity_profile hβ Z hS τ q.property.1 q.property.2.1)
      t (fun m => project (H m).1 (H m).2.1) ?_
    intro q hq
    refine le_trans (le_of_eq ?_) (spin_bound h.sobolev (fun s => (h.smooth s).continuous)
      i he t σ q hq)
    exact Finset.sum_congr rfl fun m _ => congrArg (fun z : ℂ => ‖z‖^2)
      (project_pair q (H m).1 (H m).2.1)
  have h1 (j : Fin 3) : deficit θ p * μ ≤
      ∑ m ∈ t, Angular.shifted Z β S θ (Angular.pPart j (H m).1 (H m).2.1) := by
    refine projected_occupation hβ hS hp hμ Angular.pWeight_pos (pEmbed j)
      (p_injective j) (pSpatial j) cartesianRay (p_mass j)
      (fun τ q => Angular.p_radial_identity hβ Z hS τ j q)
      t (fun m => Angular.pProject j (H m).1 (H m).2.1) ?_
    intro q hq
    refine le_trans (le_of_eq ?_) (p_spin_bound j h.sobolev (fun s => (h.smooth s).continuous)
      i he t σ q hq)
    exact Finset.sum_congr rfl fun m _ => congrArg (fun z : ℂ => ‖z‖^2)
      (p_project_pair j q (H m).1 (H m).2.1)
  have h3 := Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 j
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at h3
  have ha := add_le_add h0 h3
  rw [← Finset.sum_add_distrib] at ha
  have H' := ha.trans (Finset.sum_le_sum (s := t) fun m _ =>
    Angular.sp_lower hβ hS h₂ (H m).1 (H m).2.1)
  simp only [Angular.shifted,Finset.sum_sub_distrib,← Finset.mul_sum] at H'
  unfold μ at H'
  linarith

section Series

/- The scalar Parseval and gradient expansions in RealPauliOccupation are
private. Keep the signed energy as a difference of convergent series so that
the finite estimates can use a common set of tail indices. -/

private theorem joint_fragment (i : Fin (n+1))
    (v : Spins (n+1) → Configuration (n+1) → ℂ) (σ : Fin 2) (x : Space)
    (y : Sites n) :
    joint v ((splitParticle i).symm ((σ,x),y)) =
      joint (fun s y => fragment i v σ s (x,y)) y := by
  unfold joint fragment Function.comp
  congr 1
  · funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;>
      simp [splitParticle,insertSpin,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply]
  · funext j
    change _ = i.insertNth (α := fun _ => Space) x (fun k => (y k).2) j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;>
      simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply]

private lemma fragment_regular (i : Fin (n+1))
    {v : Spins (n+1) → Configuration (n+1) → ℂ}
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hc : ∀ s, HasCompactSupport (v s))
    (σ : Fin 2) (s : Spins n) :
    ContDiff ℝ ∞ (fragment i v σ s) ∧ HasCompactSupport (fragment i v σ s) :=
  ⟨(hv _).comp (insertSpace i).contDiff,(hc _).comp_homeomorph (insertSpace i).toHomeomorph⟩

private lemma row_mem (i : Fin (n+1))
    {v : Spins (n+1) → Configuration (n+1) → ℂ}
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hc : ∀ s, HasCompactSupport (v s))
    (σ : Fin 2) (x : Space) :
    MemLp (fun y => joint v ((splitParticle i).symm ((σ,x),y))) 2 (sitesMeasure n) := by
  simp_rw [joint_fragment]
  have H (s : Spins n) : Continuous (fun y => fragment i v σ s (x,y)) :=
    (fragment_regular i hv hc σ s).1.continuous.comp (continuous_const.prodMk continuous_id)
  refine joint_mem (fun s => (H s).memLp_of_hasCompactSupport ?_) H
  refine HasCompactSupport.intro ((fragment_regular i hv hc σ s).2.isCompact.image continuous_snd) ?_
  exact fun y hy => image_eq_zero_of_notMem_tsupport fun hm => hy ⟨(x,y),hm,rfl⟩

variable [Countable ι]

/-- Integrate one nonnegative Parseval identity at a time. -/
private theorem weighted_parseval
    (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n))
    {g : Spins (n+1) → Configuration (n+1) → ℂ}
    (hg : ∀ s, Continuous (g s)) (hc : ∀ s, HasCompactSupport (g s))
    {w : Space → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hi : ∀ s, Integrable fun x => w (x i) * ‖g s x‖^2) :
    (∀ m σ, Integrable (fun x => w x * ‖sliceFn i g (B m) σ x‖^2)) ∧
      HasSum (fun m => ∑ σ, ∫ x, w x * ‖sliceFn i g (B m) σ x‖^2)
        (∑ s, ∫ x, w (x i) * ‖g s x‖^2) := by
  let F := fun p : Site × Sites n => joint g ((splitParticle i).symm p)
  let U := fun z : Sites (n+1) => w (z i).2 * ‖joint g z‖^2
  let V := fun p : Site × Sites n => w p.1.2 * ‖F p‖^2
  have hL : MemLp F 2 (siteMeasure.prod (sitesMeasure n)) :=
    (joint_mem (fun s => (hg s).memLp_of_hasCompactSupport (hc s)) hg).comp_measurePreserving
      (splitParticle_mp i).symm
  have hU : Integrable U (sitesMeasure (n+1)) := by
    let G := fun p : Spins (n+1) × Configuration (n+1) => w (p.2 i) * ‖g p.1 p.2‖^2
    have hG : Measurable G := measurable_from_prod_countable_right
      (fun s => (hw.comp (measurable_pi_apply i)).mul ((hg s).measurable.norm.pow_const 2))
    have ht : Integrable G (Measure.count.prod volume) :=
      (integrable_prod_iff hG.aestronglyMeasurable).mpr
        ⟨Measure.ae_count_iff.mpr hi,integrable_count_iff.mpr Summable.of_finite⟩
    exact (splitSite_mp _).integrable_comp_of_integrable ht
  have he : V = U ∘ (splitParticle i).symm := by
    funext p
    have he : (splitParticle i).symm p i = p.1 := by
      simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
    simp only [Function.comp_apply,V,U,F,he]
  have hV : Integrable V (siteMeasure.prod (sitesMeasure n)) :=
    he.symm ▸ (splitParticle_mp i).symm.integrable_comp_of_integrable hU
  let b := fun (m : ι) (z : Site) => w z.2 * ‖sliceFn i g (B m) z.1 z.2‖^2
  let v := fun z : Site => ∫ y, V (z,y) ∂sitesMeasure n
  have hm (m) : AEStronglyMeasurable (b m) siteMeasure :=
    (hw.comp measurable_snd).aestronglyMeasurable.mul
      ((OAI.Coulomb.fiberContract_memLp (Lp.memLp (B m)) hL).aestronglyMeasurable.norm.pow 2)
  have hb (m) (z) : 0 ≤ b m z := mul_nonneg (hn _) (sq_nonneg _)
  have hs : ∀ᵐ z ∂siteMeasure, HasSum (fun m => b m z) (v z) := by
    filter_upwards [OAI.Coulomb.memLp_fiber_ae hL] with z hz
    unfold v V
    dsimp only
    rw [integral_const_mul]
    exact (parseval B hz).mul_left _
  have hi' (m) : Integrable (b m) siteMeasure :=
    hV.integral_prod_left.mono_nonneg (hm m) (Eventually.of_forall (hb m))
      (hs.mono fun z h => le_hasSum h m (fun j _ => hb j z))
  refine ⟨fun m σ => Measure.ae_count_iff.mp (hi' m).prod_right_ae σ,?_⟩
  have ht := Angular.integral_nonneg_series hm
    (fun m => Eventually.of_forall (hb m)) hV.integral_prod_left hs
  rw [← integral_prod _ hV,he] at ht
  have hv : (∫ z, (U ∘ (splitParticle i).symm) z ∂siteMeasure.prod (sitesMeasure n)) =
      ∑ s, ∫ x, w (x i) * ‖g s x‖^2 :=
    ((splitParticle_mp i).symm.integral_comp' U).trans (site_integral hU)
  rw [hv] at ht
  exact ht.congr_fun fun m => by
    rw [integral_prod _ (hi' m),integral_count]

private lemma weighted_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    {f : E → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    {w : E → ℝ} (hw : Continuous w) :
    Integrable (fun x => w x * ‖f x‖^2) := by
  refine (hw.mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hc.isCompact ?_)
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

private theorem value_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n))
    {w : Space → ℝ} (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) :
    (∀ m σ, Integrable (fun x => w x * ‖sliceFn i u.value (B m) σ x‖^2)) ∧
      HasSum (fun m => ∑ σ, ∫ x, w x * ‖sliceFn i u.value (B m) σ x‖^2)
        (∑ s, ∫ x, w (x i) * ‖u.value s x‖^2) :=
  weighted_parseval i B (fun s => (h.smooth s).continuous) h.compact hw.measurable hn
    (fun s => weighted_integrable (h.smooth s).continuous (h.compact s)
      (hw.comp (continuous_apply i)))

private theorem mass_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2) (formMass u) := by
  simpa only [one_mul,formMass] using (value_series h i B (w := fun _ => 1)
    continuous_const (fun _ => zero_le_one)).2

private theorem nuclear_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2 / ‖x‖)
      (∑ s, ∫ x, ‖u.value s x‖^2 / ‖x i‖) := by
  have hi (s) : Integrable fun x => ‖x i‖⁻¹ * ‖u.value s x‖^2 := by
    simpa only [div_eq_mul_inv, mul_comm] using nuclear_integrable i (h.sobolev.1 s)
      (h.sobolev.2.1 s i) (h.sobolev.2.2.1 s i)
  simpa only [div_eq_mul_inv, mul_comm] using
    (weighted_parseval i B (fun s => (h.smooth s).continuous) h.compact
      (w := fun x => ‖x‖⁻¹) (by fun_prop) (fun _ => by positivity) hi).2

private theorem potential_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) (hS : Continuous S) :
    HasSum (fun m => ∑ σ, ∫ x, S ‖x‖ * ‖sliceFn i u.value (B m) σ x‖^2)
      (∑ s, ∫ x, S ‖x i‖ * ‖u.value s x‖^2) := by
  let w := fun x : Space => max (S ‖x‖) 0
  let v := fun x : Space => max (-S ‖x‖) 0
  have hw : Continuous w := by unfold w; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  obtain ⟨iw,sw⟩ := value_series h i B hw (fun _ => le_max_right _ _)
  obtain ⟨iv,sv⟩ := value_series h i B hv (fun _ => le_max_right _ _)
  have he (x : Space) (a : ℝ) : w x * a - v x * a = S ‖x‖ * a := by
    rw [← sub_mul]
    unfold w v
    congr 1
    rcases le_total 0 (S ‖x‖) with hx | hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_sub,neg_neg]
  have htop : (∑ s, ∫ x, w (x i)*‖u.value s x‖^2) -
      (∑ s, ∫ x, v (x i)*‖u.value s x‖^2) = ∑ s, ∫ x, S ‖x i‖ * ‖u.value s x‖^2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hw' := weighted_integrable (h.smooth s).continuous (h.compact s) (hw.comp (continuous_apply i))
    have hv' := weighted_integrable (h.smooth s).continuous (h.compact s) (hv.comp (continuous_apply i))
    simp only [Function.comp_def] at hw' hv'
    rw [← integral_sub hw' hv']
    simp_rw [he]
  rw [← htop]
  refine (sw.sub sv).congr_fun fun m => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_sub (iw m σ) (iv m σ)]
  simp_rw [he]

private def K (β : ℝ) (a : Fin 3) (x : Space) (g d : ℂ) :=
  (Real.sqrt (β + ‖x‖^2) : ℂ) * d + ((x a / Real.sqrt (β + ‖x‖^2) : ℝ) : ℂ) * g

private def correction (β : ℝ) (a : Fin 3) (x : Space) :=
  (x a)^2 / (β+‖x‖^2)

private def weightedGradient (u : FormVector (n+1)) (β : ℝ) (i : Fin (n+1)) (a : Fin 3)
    (s : Spins (n+1)) (x : Configuration (n+1)) :=
  K β a (x i) (u.value s x) (u.gradient s i a x)

private theorem weightedGradient_regular (h : SmoothState u) {β : ℝ} (hβ : 0 < β)
    (i : Fin (n+1)) (a : Fin 3) (s) :
    Continuous (weightedGradient u β i a s) ∧ HasCompactSupport (weightedGradient u β i a s) := by
  have h1 := (h.smooth s).continuous
  have h2 := (h.grad_smooth i a s).continuous
  constructor
  · unfold weightedGradient K
    fun_prop (disch := intros; positivity)
  refine HasCompactSupport.intro ((h.compact s).isCompact.union (h.grad_compact i a s).isCompact) ?_
  intro x hx
  rw [Set.mem_union,not_or] at hx
  simp [weightedGradient,K,image_eq_zero_of_notMem_tsupport hx.1,
    image_eq_zero_of_notMem_tsupport hx.2]

private lemma weightedGradient_slice (h : SmoothState u) (β : ℝ)
    (i : Fin (n+1)) (a : Fin 3) (e : TailL2 n) (σ : Fin 2) (x : Space) :
    sliceFn i (weightedGradient u β i a) e σ x =
      K β a x (sliceFn i u.value e σ x) (lineDeriv ℝ (sliceFn i u.value e σ) x (spaceDirections a)) := by
  rw [(h.slice_regular i e σ).2.2]
  let c := (Real.sqrt (β + ‖x‖^2) : ℂ)
  let d := ((x a / Real.sqrt (β + ‖x‖^2) : ℝ) : ℂ)
  have i1 := (OAI.Coulomb.integrable_star_mul (Lp.memLp e)
    (row_mem i (h.grad_smooth i a) (h.grad_compact i a) σ x)).const_mul c
  have i2 := (OAI.Coulomb.integrable_star_mul (Lp.memLp e)
    (row_mem i h.smooth h.compact σ x)).const_mul d
  unfold sliceFn K
  rw [← integral_const_mul,← integral_const_mul,← integral_add i1 i2]
  apply integral_congr_ae
  filter_upwards with y
  have he : ((splitParticle i).symm ((σ,x),y) i).2 = x := by
    simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
  simp only [joint,weightedGradient, K,he,c,d]
  ring

private theorem kinetic_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) {β : ℝ} (hβ : 0 < β) (a : Fin 3) :
    HasSum (fun m => ∑ σ, ∫ x, betaKinetic β x a (sliceFn i u.value (B m) σ x)
      (lineDeriv ℝ (sliceFn i u.value (B m) σ) x (spaceDirections a)))
      (∑ s, ∫ x, betaKinetic β (x i) a (u.value s x) (u.gradient s i a x)) := by
  let G := weightedGradient u β i a
  have hG (s) := weightedGradient_regular h hβ i a s
  have hIG (s) : Integrable (fun x => ‖G s x‖^2) :=
    ((hG s).1.memLp_of_hasCompactSupport (hG s).2).norm.integrable_sq
  have hk := weighted_parseval i B (g := G) (fun s => (hG s).1) (fun s => (hG s).2)
    (w := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun s => by simpa using hIG s)
  simp only [one_mul] at hk
  have hW : Continuous (correction β a) := by
    unfold correction
    fun_prop (disch := intros; positivity)
  obtain ⟨iC,sC⟩ := value_series h i B hW (fun x => by unfold correction; positivity)
  have htop : (∑ s, ∫ x, ‖G s x‖^2) -
      (∑ s, ∫ x, correction β a (x i) * ‖u.value s x‖^2) =
      ∑ s, ∫ x, betaKinetic β (x i) a (u.value s x) (u.gradient s i a x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hC := weighted_integrable (h.smooth s).continuous (h.compact s)
      (hW.comp (continuous_apply i))
    simp only [Function.comp_def] at hC
    rw [← integral_sub (hIG s) hC]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (betaKinetic_sqrt hβ (x i) a (u.value s x) (u.gradient s i a x)).symm)
  rw [← htop]
  refine (hk.2.sub sC).congr_fun fun m => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_sub (hk.1 m σ) (iC m σ)]
  unfold G
  simp_rw [weightedGradient_slice h, betaKinetic_sqrt hβ]
  rfl

private theorem energy_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) (Z : ℝ) {β : ℝ} (hβ : 0 < β) (hS : Continuous S) :
    HasSum (fun m => ∑ σ, qBetaScreened Z β S (sliceFn i u.value (B m) σ))
      (qBetaScreenedAt Z β S u i) := by
  have hk := hasSum_sum (s := Finset.univ) (fun a _ => kinetic_series h i B hβ a)
  have H := (((hk.mul_left (1/2 : ℝ)).sub
    ((nuclear_series h i B).mul_left (Z*β))).add (potential_series h i B hS))
  unfold qBetaScreenedAt qBetaAt
  rw [Finset.sum_comm]
  refine H.congr_fun fun m => ?_
  simp only [qBetaScreened,qBeta,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem particle_sp (hβ : 0 < (β:ℝ)) (hS : Continuous S)
    (hs : ChannelBounds (screenedIndex Z S) β θ 0 s)
    (hp : ChannelBounds (screenedIndex Z S) β θ 1 p)
    (h₂ : ∀ v, 0 ≤ radialFormComplex Z β S 2 θ v)
    (h : SmoothState u) (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n)) :
    θ * formMass u + 2 * ((deficit θ s + 3*deficit θ p)*(formMass u / ((n+1 : ℕ) : ℝ))) ≤
      qBetaScreenedAt Z β S u i := by
  have hm : Tendsto (fun t : Finset ι => ∑ m ∈ t, ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2)
      atTop (𝓝 (formMass u)) := mass_series h i B
  have he : Tendsto (fun t : Finset ι => ∑ m ∈ t, ∑ σ,
      qBetaScreened Z β S (sliceFn i u.value (B m) σ))
      atTop (𝓝 (qBetaScreenedAt Z β S u i)) := energy_series h i B Z hβ hS
  refine le_of_tendsto_of_tendsto ((hm.const_mul (θ:ℝ)).add_const _) he
    (Eventually.of_forall fun t => ?_)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
    finite_spin hβ hS hs hp h₂ h i σ B.orthonormal t)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  dsimp only
  rw [Finset.sum_comm,Finset.sum_comm (s := t) (t := Finset.univ)]
  exact H

end Series

theorem smooth_sp (hβ : 0 < (β:ℝ)) (hS : Continuous S)
    (hs : ChannelBounds (screenedIndex Z S) β θ 0 s)
    (hp : ChannelBounds (screenedIndex Z S) β θ 1 p)
    (h₂ : ∀ v, 0 ≤ radialFormComplex Z β S 2 θ v)
    (h : SmoothState u) :
    occupationLower (n+1) θ s p * formMass u ≤ ∑ i, qBetaScreenedAt Z β S u i := by
  obtain ⟨w,B,hB⟩ := exists_hilbertBasis ℂ (TailL2 n)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hsep : MeasureTheory.IsSeparable (sitesMeasure n) := isSeparable_of_sigmaFinite (sitesMeasure n)
  have hsc : SecondCountableTopology (TailL2 n) := Lp.SecondCountableTopology
  have : Countable w :=
    OAI.Coulomb.orthonormal_subtype_countable (hB ▸ B.orthonormal)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => particle_sp hβ hS hs hp h₂ h i B)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  refine le_trans (le_of_eq ?_) H
  change (((n+1:ℕ):ℝ)*θ + 2*deficit θ s + 6*deficit θ p) * formMass u = _
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  field_simp
  ring

end MultiLevel

open SecondPeriod (ChannelBounds OccupationBounds occupationLower)

theorem radial_nonneg_of_index_zero {Z β τ : ℝ} {S : ℝ → ℝ} {ell : ℕ}
    (h : screenedIndex Z S β ell τ = 0) (u : RadialTestComplex) :
    0 ≤ radialFormComplex Z β S ell τ u := by
  by_contra! hu
  have hs (a : ℂ) : radialFormComplex Z β S ell τ (a • u) =
      ‖a‖^2 * radialFormComplex Z β S ell τ u := by
    unfold radialFormComplex
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [radialDensity,Submodule.coe_smul_of_tower,Pi.smul_apply,deriv_const_smul a
      (u.property.1.differentiable (by simp) r),norm_smul,mul_pow]
    ring
  have h0 : u ≠ 0 := by
    have hz := hs 0
    simp only [zero_smul,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at hz
    intro he
    exact hu.ne ((congrArg (radialFormComplex Z β S ell τ) he).trans hz)
  let V := Submodule.span ℂ {u}
  have hn : ∀ x : V, x ≠ 0 → radialFormComplex Z β S ell τ x.val < 0 := by
    intro x hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp x.property
    have hne : a ≠ 0 := by
      intro hz
      apply hx
      exact Subtype.ext (ha.symm.trans (by rw [hz,zero_smul]; rfl))
    rw [← ha,hs]
    exact mul_neg_of_pos_of_neg (by positivity) hu
  have hi : (Module.finrank ℂ V : ℕ∞) ≤ screenedIndex Z S β ell τ :=
    le_iSup_of_le V (le_iSup_of_le (FiniteDimensional.span_singleton ℂ u)
      (le_iSup_of_le hn le_rfl))
  rw [h,show Module.finrank ℂ V = 1 from finrank_span_singleton h0] at hi
  norm_num at hi

variable {n : ℕ} {Z : ℝ} {S : ℝ → ℝ} {β floor : ℚ} {s p : List ℚ}

/-- Only the d-channel floor is required in addition to the two finite lists. -/
theorem sp_channel_occupation_of_channels (hβ : 0 < β) (hS : Continuous S)
    (hs : ChannelBounds (screenedIndex Z S) β floor 0 s)
    (hp : ChannelBounds (screenedIndex Z S) β floor 1 p)
    (h₂ : ∀ v : RadialTestComplex, 0 ≤ radialFormComplex Z β S 2 floor v)
    (u : fermionGraph (n+1)) {R : ℝ} (hbox : SupportedInBox (graphFormVector u) R) :
    occupationLower (n+1) floor s p * ‖fermionGraphValue (n+1) u‖^2 ≤
      ∑ i, qBetaScreenedAt Z β S (graphFormVector u) i :=
  screened_lower_of_smooth Z β _ hS u hbox (fun _ hv hc hk hd =>
    MultiLevel.smooth_sp (Rat.cast_pos.mpr hβ) hS hs hp h₂ ⟨hv,hc,hk,hd⟩)

/-- Each radial s deficit occurs twice and each radial p deficit six times. -/
theorem sp_channel_occupation (hβ : 0 < β) (hS : Continuous S)
    (hb : OccupationBounds (screenedIndex Z S) β floor s p)
    (u : fermionGraph (n+1)) {R : ℝ} (hbox : SupportedInBox (graphFormVector u) R) :
    occupationLower (n+1) floor s p * ‖fermionGraphValue (n+1) u‖^2 ≤
      ∑ i, qBetaScreenedAt Z β S (graphFormVector u) i :=
  sp_channel_occupation_of_channels hβ hS hb.1 hb.2.1
    (radial_nonneg_of_index_zero (hb.2.2 2 le_rfl)) u hbox

theorem sp_channel_occupation_cutState (hβ : 0 < β) (hS : Continuous S)
    (hb : OccupationBounds (screenedIndex Z S) β floor s p)
    (F : fermionGraph (n+1)) (k : ℕ) :
    occupationLower (n+1) floor s p * ‖fermionGraphValue (n+1) (cutState F k)‖^2 ≤
      qBetaScreenedSum Z β S (cutState F k) := by
  apply sp_channel_occupation hβ hS hb _ (R := 2 * truncationRadius k)
  intro s
  filter_upwards [cut_support F k s] with x hx h
  obtain ⟨i,hi⟩ := h
  exact (hx (fun h => hi.not_ge (h i))).1

export Angular (sphere_poincare_six pAvg pProject pPart highPart sp_decomposition
  p_radial_identity highPart_data sp_mass_orthogonal sp_q_orthogonal angular_lower_two sp_lower)

namespace Angular
open Occupation

/- Subtraction of two weighted identities cancels the radial drift and leaves
the ordinary Dirichlet integral. V may be any continuous extension from the
exterior, since the inner ball is a zero set for every projected profile. -/

def ordinary (V : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ) :=
  shifted 0 2 V τ f - shifted 0 1 (fun _ => 0) 0 f

def ordinaryRay (V : ℝ → ℝ) (ell : ℕ) (τ : ℝ) (p : ℝ → ℂ) :=
  ∫ r in Ioi (0:ℝ), rayEnergy 0 2 V ell τ p r - rayEnergy 0 1 (fun _ => 0) ell 0 p r

variable {V : ℝ → ℝ} {f : Space → ℂ} {D : Space → Deriv3}

theorem ordinary_eq (hV : Continuous V) (τ : ℝ) (h : Regular f D) :
    ordinary V τ f = ∫ x, (∑ a, ‖lineDeriv ℝ f x (spaceDirections a)‖^2)/2 +
      (V ‖x‖ - τ) * ‖f x‖^2 := by
  obtain ⟨hi,he⟩ := h.energy_integral 0 2 hV τ
  obtain ⟨hj,hj'⟩ := h.energy_integral 0 1 (S := fun _ => 0) continuous_const 0
  rw [ordinary,shifted,shifted,← he,← hj',← integral_sub hi hj]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x : Space, x ≠ 0 by rw [ae_iff]; simp] with x hx
  simp only [energyDensity_eq, (h.line x hx _).lineDeriv]
  ring

theorem ordinaryRay_eq (hV : Continuous V) (ell : ℕ) (τ : ℝ)
    {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    ordinaryRay V ell τ p =
      ∫ r in Ioi (0:ℝ), ‖deriv (fun t : ℝ => t • p t) r‖^2 / 2 +
        (ell*((ell:ℝ)+1)/(2*r^2) + V r - τ) * ‖r • p r‖^2 := by
  let B := fun r : ℝ => r/2 * ‖p r‖^2
  let G := fun r : ℝ => ‖p r‖^2/2 + r * ⟪p r,deriv p r⟫_ℝ
  have hv := hp.continuous
  have hd := hp.continuous_deriv (by simp)
  have hb : Continuous B := by unfold B; fun_prop
  have hg : IntegrableOn G (Ioi 0) := by
    apply Integrable.integrableOn
    apply Continuous.integrable_of_hasCompactSupport (by unfold G; fun_prop)
    refine HasCompactSupport.intro hc.isCompact ?_
    intro r hr
    simp [G,image_eq_zero_of_notMem_tsupport hr]
  have ht : Tendsto B atTop (𝓝 0) := by
    obtain ⟨R,hR⟩ := hc.isCompact.bddAbove
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    simp [B,image_eq_zero_of_notMem_tsupport (show r ∉ tsupport p from
      fun hm => hr.not_ge (hR hm))]
  have hd' (r : ℝ) (_ : 0 < r) : HasDerivAt B (G r) r := by
    convert! ((hasDerivAt_id' r).div_const 2).mul
      (hp.differentiable (by simp) r).hasDerivAt.norm_sq using 1
    unfold G
    ring
  have H := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f' := G) hb.continuousWithinAt hd' hg ht
  rw [show B 0 = 0 by simp [B],sub_zero] at H
  have hi := (rayEnergy_integrable 0 2 hV ell τ hp hc).integrableOn (s := Ioi 0)
  have hj := (rayEnergy_integrable 0 1 (S := fun _ => 0) continuous_const ell 0 hp hc).integrableOn
    (s := Ioi 0)
  conv_lhs => rw [← add_zero (ordinaryRay V ell τ p),← H,ordinaryRay,← integral_add (hi.sub' hj) hg]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  have he : HasDerivAt (fun t : ℝ => t • p t) (r • deriv p r + (1:ℝ) • p r) r :=
    (hasDerivAt_id' r).smul (hp.differentiable (by simp) r).hasDerivAt
  rw [he.deriv,one_smul,norm_add_sq_real,real_inner_smul_left,real_inner_comm (p r) (deriv p r)]
  simp only [rayEnergy,rayKinetic,G,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  ring

private theorem ordinaryRay_diff (hV : Continuous V) (ell : ℕ) (τ : ℝ)
    {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    ordinaryRay V ell τ p =
      radialFormComplex 0 2 V ell τ (rayTest (by norm_num : (0:ℝ) < 2) p hp hc) -
      radialFormComplex 0 1 (fun _ => 0) ell 0 (rayTest zero_lt_one p hp hc) := by
  rw [radialForm_eq_rayEnergy (by norm_num : (0:ℝ) < 2) 0 hV,
    radialForm_eq_rayEnergy zero_lt_one 0 continuous_const]
  exact integral_sub (rayEnergy_integrable 0 2 hV ell τ hp hc).integrableOn
    (rayEnergy_integrable 0 1 continuous_const ell 0 hp hc).integrableOn

theorem ordinary_s (hV : Continuous V) (τ : ℝ) (p : Profile) :
    ordinary V τ (spatial p) = 4 * Real.pi * ordinaryRay V 0 τ p.val := by
  rw [ordinaryRay_diff hV 0 τ p.property.1 p.property.2.1, mul_sub,
    radial_identity_profile (by norm_num : (0:ℝ) < 2) 0 hV,
    radial_identity_profile zero_lt_one 0 continuous_const]
  rfl

theorem ordinary_p (hV : Continuous V) (τ : ℝ) (i : Fin 3) (p : Profile) :
    ordinary V τ (pSpatial i p) = pWeight * ordinaryRay V 1 τ (pRay p) := by
  rw [ordinaryRay_diff hV 1 τ (pRay_smooth p) (pRay_compact p),mul_sub]
  exact (congrArg₂ (· - ·) (p_radial_identity (by norm_num : (0:ℝ) < 2) 0 hV τ i p)
    (p_radial_identity zero_lt_one 0 (S := fun _ => 0) continuous_const 0 i p)).symm

theorem sp_ordinary (hV : Continuous V) (τ : ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ordinary V τ f = ordinary V τ (radialPart f) +
      (∑ i, ordinary V τ (pPart i hf hc)) + ordinary V τ (highPart hf hc) := by
  unfold ordinary
  rw [sp_shifted 0 2 hV τ hf hc,sp_shifted 0 1 continuous_const 0 hf hc,Finset.sum_sub_distrib]
  ring

theorem sp_zero_ball {b : ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : ∀ x : Space, ‖x‖ ≤ b → f x = 0) :
    (∀ r : ℝ, |r| ≤ b → sphereAvg f r = 0) ∧
    (∀ i r, |r| ≤ b → pRay (pProject i hf hc) r = 0) ∧
    (∀ x : Space, ‖x‖ ≤ b → highPart hf hc x = 0) := by
  have hs (r : ℝ) (hr : |r| ≤ b) : sphereAvg f r = 0 := by
    unfold sphereAvg sphereInt
    rw [setIntegral_eq_zero_of_forall_eq_zero,smul_zero]
    exact fun t ht => setIntegral_eq_zero_of_forall_eq_zero fun φ _ =>
      h _ (by simpa [norm_smul,unitVec_norm ht] using hr)
  have hp (i r) (hr : |r| ≤ b) : pRay (pProject i hf hc) r = 0 := by
    rw [pProject_ray,pAvg,moment,setIntegral_eq_zero_of_forall_eq_zero,smul_zero]
    intro z hz
    have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
    rw [h _ (by simpa [norm_smul,hw] using hr),smul_zero]
  refine ⟨hs,hp,fun x hx => ?_⟩
  have hr : |‖x‖| ≤ b := by simpa using hx
  have he (i) : pPart i hf hc x = 0 := by
    by_cases hx' : x = 0
    · simp [pPart,pSpatial,hx']
    have he' := hp i ‖x‖ hr
    unfold pRay at he'
    rw [pPart,pSpatial,(smul_eq_zero.mp he').resolve_left (norm_ne_zero_iff.mpr hx'),smul_zero]
  simp only [highPart,Pi.sub_apply,he,angPart,radialPart,hs _ hr,h _ hx,sub_zero]

private def compensated (β : ℝ) (V : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ)
    (D : Space → Deriv3) (p : Triple) :=
  polarPull (fun x => energyDensity 0 β V τ x (f x) (D x)) p - excess β f D p

private theorem compensated_ray (h : Wave f D) (β : ℝ) (V : ℝ → ℝ) (τ : ℝ)
    {z : Angle} (hz : z ∈ angles) {r : ℝ} (hr : 0 < r) :
    compensated β V τ f D (r,z) = rayEnergy 0 β V 2 τ (fun s => f (s • omegaVec z)) r := by
  have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  have hn : ‖r • omegaVec z‖ = r := by simp [norm_smul,hw,abs_of_pos hr]
  dsimp only [compensated,polarPull]
  rw [smul_eq_mul,energyDensity_eq,hn,frame_energy _ hz.1 z.2]
  simp only [rayEnergy,rayKinetic,h.ray_deriv hw hr,map_smul,real_inner_smul_right,
    excess,evalSphere,evalDir,Nat.cast_ofNat]
  dsimp only [latVec,lngVec,omegaVec,Function.uncurry]
  ring

private abbrev polarMeasure :=
  ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict angles))

private theorem compensated_eq (h : Wave f D) (β : ℝ) (hV : Continuous V) (τ : ℝ) :
    Integrable (compensated β V τ f D) polarMeasure ∧
    shifted 0 β V τ f = (∫ q, compensated β V τ f D q ∂polarMeasure) +
      ∫ q, excess β f D q ∂polarMeasure := by
  obtain ⟨hi,he⟩ := h.energy_integral 0 β hV τ
  refine ⟨(polar_data hi).1.sub' (excess_int β h),?_⟩
  unfold compensated
  rw [shifted,← he,(polar_data hi).2,
    integral_sub (polar_data hi).1 (excess_int β h),sub_add_cancel]

theorem ordinary_high_lower (hV : Continuous V) {τ b : ℝ}
    (h₂ : ∀ p : ℝ → ℂ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∀ r, |r| ≤ b → p r = 0) → 0 ≤ ordinaryRay V 2 τ p)
    (h : Wave f D) (hm : MeanZero f) (hz : ∀ i r, 0 < r → moment i f r = 0)
    (hf : ∀ x : Space, ‖x‖ ≤ b → f x = 0) : 0 ≤ ordinary V τ f := by
  obtain ⟨hi,he⟩ := compensated_eq h 2 hV τ
  obtain ⟨hj,he'⟩ := compensated_eq h 1 (V := fun _ => 0) continuous_const 0
  rw [ordinary,he,he',add_sub_add_comm,← integral_sub hi hj,
    ← integral_sub (excess_int 2 h) (excess_int 1 h)]
  apply add_nonneg
  · rw [integral_prod_symm _ (hi.sub' hj)]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem angle_compact.measurableSet] with z hz
    have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
    refine (h₂ _ (h.ray _ hw) (ray_compact h.compact hw) (fun r hr =>
      hf _ (by simpa [norm_smul,hw] using hr))).trans_eq ?_
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr =>
      (congrArg₂ (· - ·) (compensated_ray h 2 V τ hz hr)
        (compensated_ray h 1 (fun _ => 0) 0 hz hr)).symm
  rw [integral_prod _ ((excess_int 2 h).sub' (excess_int 1 h))]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 < 1 + r^2 := by positivity
  refine (div_nonneg (excess_nonneg zero_lt_one h hm hz hr) hp.le).trans_eq ?_
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [excess]
  field_simp
  ring

/-- Exterior angular estimate before imposing one-dimensional index bounds.
The potential can be extended continuously inside the excluded ball. -/
theorem exterior_sp_lower (hV : Continuous V) {τ b : ℝ}
    (h₂ : ∀ p : ℝ → ℂ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∀ r, |r| ≤ b → p r = 0) → 0 ≤ ordinaryRay V 2 τ p)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : ∀ x : Space, ‖x‖ ≤ b → f x = 0) :
    4 * Real.pi * ordinaryRay V 0 τ (sphereAvg f) +
      (∑ i, pWeight * ordinaryRay V 1 τ (pAvg i f)) ≤ ordinary V τ f := by
  obtain ⟨⟨_,hg⟩,hm,hz⟩ := highPart_data hf hc
  rw [sp_ordinary hV τ hf hc]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right
    (ordinary_high_lower hV h₂ hg hm (fun i r _ => hz i r) (sp_zero_ball hf hc h).2.2))
  refine congrArg₂ (· + ·) (ordinary_s hV τ (project hf hc)).symm
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [pPart,ordinary_p hV,pProject_ray]

theorem exteriorRay_eq (hV : Continuous V) (ell : ℕ) (τ : ℝ)
    {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    {b : ℝ} (hb : 0 ≤ b) (hz : ∀ r, |r| ≤ b → p r = 0) :
    ordinaryRay V ell τ p =
      ∫ r in Ioi b, ‖deriv (fun t : ℝ => t • p t) r‖^2 / 2 +
        (ell*((ell:ℝ)+1)/(2*r^2) + V r - τ) * ‖r • p r‖^2 := by
  rw [ordinaryRay_eq hV ell τ hp hc,← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ b by rw [ae_iff]; simp] with r hr
  rcases lt_or_gt_of_ne hr with h | h
  · rw [indicator_of_notMem (show r ∉ Ioi b from fun H => h.not_ge (le_of_lt H))]
    by_cases hr : 0 < r
    · have he : (fun t : ℝ => t • p t) =ᶠ[𝓝 r] (fun _ => (0:ℂ)) := by
        filter_upwards [Ioo_mem_nhds hr h] with t ht
        rw [hz t (by rw [abs_of_pos ht.1]; exact ht.2.le),smul_zero]
      rw [indicator_of_mem (show r ∈ Ioi 0 from hr)]
      simp only [he.deriv_eq]
      simp [hz r (by rw [abs_of_pos hr]; exact h.le)]
    exact indicator_of_notMem (show r ∉ Ioi 0 from hr) _
  rw [indicator_of_mem (show r ∈ Ioi 0 from lt_of_le_of_lt hb h),
    indicator_of_mem (show r ∈ Ioi b from h)]

end Angular

export Angular (ordinary ordinaryRay ordinary_eq ordinaryRay_eq sp_zero_ball sp_ordinary
  exterior_sp_lower exteriorRay_eq)
end
end W4Ionization.Unconditional
