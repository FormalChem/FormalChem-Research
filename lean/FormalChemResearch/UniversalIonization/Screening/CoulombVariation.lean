module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

open MeasureTheory
open scoped ENNReal

abbrev Position := EuclideanSpace ℝ (Fin 3)

noncomputable def radialMomentWeight (s : ℝ) (x : Position) : ℝ≥0∞ :=
  ENNReal.ofReal (‖x‖^(s-1))

noncomputable def coulombWeight (s : ℝ) (p : Position × Position) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖p.1‖^s+‖p.2‖^s)/2) / ENNReal.ofReal (dist p.1 p.2)

/-- Domain of the weighted Coulomb quotient in HPS (4.1). The Fourier sign of a
    real measure has no effect on the squared modulus in the Sobolev norm. -/
structure CoulombTrial (s : ℝ) where
  measure : Measure Position
  probability : IsProbabilityMeasure measure
  sobolev : Integrable (fun k : Position => ‖charFun measure k‖^2/(1+‖k‖^2))
  moment_pos : 0 < ∫⁻ x, radialMomentWeight s x ∂measure
  moment_finite : (∫⁻ x, radialMomentWeight s x ∂measure) ≠ ∞

noncomputable def CoulombTrial.quotient {s : ℝ} (trial : CoulombTrial s) : ℝ≥0∞ :=
  (∫⁻ p, coulombWeight s p ∂(trial.measure.prod trial.measure)) /
    (∫⁻ x, radialMomentWeight s x ∂trial.measure)

noncomputable def beta3D (s : ℝ) : ℝ≥0∞ :=
  ⨅ trial : CoulombTrial s, trial.quotient

theorem beta3D_le_trial {s : ℝ} (trial : CoulombTrial s) : beta3D s ≤ trial.quotient :=
  iInf_le _ trial

private theorem moment_comparison {s r t : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (r^(s-1)+t^(s-1))*(r+t) ≤ 2*(r^s+t^s) := by
  have hpow (a : ℝ) (ha : 0 ≤ a) : a^s = a^(s-1)*a := by
    nth_rw 1 [show s = (s-1)+1 by ring]
    rw [Real.rpow_add_of_nonneg ha (sub_nonneg.mpr hs) (by norm_num),Real.rpow_one]
  rw [hpow r hr,hpow t ht]
  rcases le_total r t with h | h
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.rpow_le_rpow hr h (sub_nonneg.mpr hs)))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.rpow_le_rpow ht h (sub_nonneg.mpr hs)))]

private theorem weighted_point_lower {s : ℝ} (hs : 1 < s) (x y : Position) :
    ENNReal.ofReal (1/4) * (radialMomentWeight s x + radialMomentWeight s y) ≤
      coulombWeight s (x,y) := by
  by_cases hxy : x = y
  · subst y
    by_cases hzero : x = 0
    · subst x
      simp [radialMomentWeight,coulombWeight,Real.zero_rpow (sub_pos.mpr hs).ne']
    · have hn := norm_pos_iff.mpr hzero
      have hv : ENNReal.ofReal ((‖x‖^s+‖x‖^s)/2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      unfold coulombWeight
      rw [dist_self,ENNReal.ofReal_zero,ENNReal.div_zero hv]
      exact le_top
  have hdist := dist_pos.mpr hxy
  rw [coulombWeight, ← ENNReal.ofReal_div_of_pos hdist,radialMomentWeight,radialMomentWeight,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hdist).mpr
  have h := moment_comparison hs.le (norm_nonneg x) (norm_nonneg y)
  have hd := dist_le_norm_add_norm x y
  nlinarith only [h, mul_le_mul_of_nonneg_left hd (show 0 ≤ ‖x‖^(s-1)+‖y‖^(s-1) by positivity)]

theorem beta3D_ge_half {s : ℝ} (hs : 1 < s) : (1/2:ℝ≥0∞) ≤ beta3D s := by
  apply le_iInf
  intro trial
  let μ := trial.measure
  let _ : IsProbabilityMeasure μ := trial.probability
  let w := radialMomentWeight s
  have hm : Measurable w := by
    change Measurable (fun x : Position => ENNReal.ofReal (‖x‖^(s-1)))
    fun_prop
  have hfst : Measurable (fun p : Position × Position => w p.1) := hm.comp measurable_fst
  have hsnd : Measurable (fun p : Position × Position => w p.2) := hm.comp measurable_snd
  have h₁ : ∫⁻ p : Position × Position, w p.1 ∂(μ.prod μ) = ∫⁻ x, w x ∂μ := by
    rw [lintegral_prod _ hfst.aemeasurable]
    simp
  have h₂ : ∫⁻ p : Position × Position, w p.2 ∂(μ.prod μ) = ∫⁻ x, w x ∂μ := by
    rw [lintegral_prod_symm _ hsnd.aemeasurable]
    simp
  have h := lintegral_mono (μ := μ.prod μ) (fun p => weighted_point_lower hs p.1 p.2)
  change ∫⁻ p : Position × Position, ENNReal.ofReal (1/4)*(w p.1+w p.2) ∂(μ.prod μ) ≤ _ at h
  have hadd : Measurable (fun p : Position × Position => w p.1+w p.2) := hfst.add hsnd
  rw [lintegral_const_mul _ hadd,
    lintegral_add_left hfst,h₁,h₂,← two_mul,← mul_assoc] at h
  apply (ENNReal.le_div_iff_mul_le (Or.inl trial.moment_pos.ne') (Or.inl trial.moment_finite)).mpr
  have he : ENNReal.ofReal (1/4)*2 = (1/2:ℝ≥0∞) := by
    calc
      _ = ENNReal.ofReal ((1/4:ℝ)*2) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ = ENNReal.ofReal (1/2) := by norm_num
      _ = 1/2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [he] at h
  exact h

theorem reciprocal_bound_of_ceiling {s : ℝ} (h : beta3D s ≤ 4769/5000) :
    (5000/4769:ℝ≥0∞) ≤ 1/beta3D s := by
  rw [one_div]
  convert ENNReal.inv_le_inv.mpr h using 1
  rw [ENNReal.inv_div (by simp) (by norm_num)]

theorem CoulombTrial.nonempty_witness (s : ℝ) (hs : 1 ≤ s) : Nonempty (CoulombTrial s) := by
  let μ := ProbabilityTheory.stdGaussian Position
  have hchar (k : Position) : ‖charFun μ k‖ = Real.exp (-‖k‖^2/2) := by
    rw [ProbabilityTheory.charFun_stdGaussian, Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow, ← Complex.ofReal_neg]
  have hmoment : Integrable (fun x : Position => ‖x‖^(s-1)) μ := by
    have hin := ProbabilityTheory.IsGaussian.memLp_id μ (ENNReal.ofReal (s-1)) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal (sub_nonneg.mpr hs)] using hin.integrable_norm_rpow'
  refine ⟨⟨μ,inferInstance,?_,?_,(lintegral_ofReal_ne_top_iff_integrable hmoment.1
    (ae_of_all _ (fun x => Real.rpow_nonneg (norm_nonneg x) _))).mpr hmoment⟩⟩
  · have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (show 0 < (1:ℂ).re by norm_num) (0:ℂ) (0:Position)).norm
    apply hg.mono' (by
      simp_rw [hchar]
      apply Measurable.aestronglyMeasurable
      exact (by fun_prop : Measurable (fun k : Position => Real.exp (-‖k‖^2/2)^2)).div (by fun_prop))
    apply ae_of_all
    intro k
    simp only [hchar, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.exp (-‖k‖^2/2)^2/(1+‖k‖^2))]
    simp only [zero_mul,add_zero,neg_one_mul,Complex.norm_exp]
    have hre : (-(‖k‖:ℂ)^2).re = -‖k‖^2 := by norm_cast
    rw [hre, ← Real.exp_nat_mul]
    push_cast
    rw [show (2:ℝ)*(-‖k‖^2/2) = -‖k‖^2 by ring]
    exact div_le_self (Real.exp_pos _).le (by nlinarith [sq_nonneg ‖k‖])
  · by_contra! h
    have hz := (lintegral_eq_zero_iff (f := radialMomentWeight s) (μ := μ) (by
      change Measurable (fun x : Position => ENNReal.ofReal (‖x‖^(s-1)))
      fun_prop)).mp (nonpos_iff_eq_zero.mp h)
    have hx : ∀ᵐ x ∂μ, x = 0 := by
      filter_upwards [hz] with x h0
      by_contra hne
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) (s-1))).ne' h0
    let k : Position := PiLp.single 2 0 1
    have hk : ‖k‖ = 1 := by simp [k]
    have h1 : charFun μ k = 1 := by
      rw [charFun_apply]
      calc
        _ = ∫ _ : Position, (1:ℂ) ∂μ := integral_congr_ae (by
          filter_upwards [hx] with x hx'
          simp [hx'])
        _ = _ := by simp [μ]
    have H := hchar k
    rw [h1,hk,norm_one] at H
    have he : Real.exp (-1^2/2:ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

end AtomicIonization.Universal
