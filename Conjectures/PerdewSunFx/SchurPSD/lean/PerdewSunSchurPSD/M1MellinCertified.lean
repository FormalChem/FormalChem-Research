import PerdewSunSchurPSD.M1MellinCertDataGaussianReal
import PerdewSunSchurPSD.M1ContactBridge

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace PerdewSunSchurPSD
private theorem width_dilation (s p q a b r : ℝ) (hs : 0 < s) :
    gaussMellinKernel (s*p) (s*q) a b r = gaussMellinKernel p q a b (s*r) := by
  have hv : mellinVariance (s*p) (s*q) a b = s^2*mellinVariance p q a b := by
    unfold mellinVariance
    rw [show a*(s*p) = s*(a*p) by ring, show b*(s*q) = s*(b*q) by ring]
    simp only [mul_inv_rev, mul_pow, ← mul_assoc, ← add_mul, ← inv_pow, inv_inv]
  have ht (x : ℝ) : 2*(s^2*x)/(s*p*(s*q)) = 2*x/(p*q) := by
    rw [show s*p*(s*q) = s^2*(p*q) by ring, show 2*(s^2*x) = s^2*(2*x) by ring]
    exact mul_div_mul_left _ _ (pow_pos hs 2).ne'
  have huv (x : ℝ) : s^2*x*r^2 = x*(s*r)^2 := by ring
  simp only [gaussMellinKernel,hv,ht,neg_mul,huv]

private theorem gram_dilation {M K : ℕ} (s : ℝ) (hs : 0 < s) (p : Fin M → ℝ)
    (C : Fin K → Fin M → ℝ) (t u : ℝ) :
    gaussMellinGram (fun i => s*p i) (fun l i => Real.sqrt s*C l i) 1 t u =
      s * gaussMellinGram p C 1 t (s*u) := by
  change (∑ l, ∑ i, ∑ j, (Real.sqrt s*C l i) * (Real.sqrt s*C l j) *
    gaussMellinKernel (s*p i) (s*p j) 1 t u) =
      s * ∑ l, ∑ i, ∑ j, C l i * C l j * gaussMellinKernel (p i) (p j) 1 t (s*u)
  simp only [Finset.mul_sum,width_dilation _ _ _ _ _ _ hs]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [mul_mul_mul_comm,Real.mul_self_sqrt hs.le]; ring

private theorem dilation_moment (s : ℝ) (hs : 0 < s) (g : ℝ → ℝ)
    (hi : IntegrableOn (fun u : ℝ => u^2*g u) (Set.Ioi 0)) :
    IntegrableOn (fun u : ℝ => u^2*(s*g (s*u))) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0:ℝ), u^2*(s*g (s*u)) =
      s⁻¹*(s⁻¹*∫ u in Set.Ioi (0:ℝ), u^2*g u) := by
  have he : (fun u : ℝ => u^2*(s*g (s*u))) = fun u => s⁻¹*((s*u)^2*g (s*u)) := by
    funext u
    field_simp
  rw [he]
  constructor
  · apply Integrable.const_mul
    exact (integrableOn_Ioi_comp_mul_left_iff (fun u => u^2*g u) 0 hs).mpr
      (by simpa only [mul_zero] using hi)
  · rw [integral_const_mul,integral_comp_mul_left_Ioi (fun u => u^2*g u) 0 hs,mul_zero,smul_eq_mul]

open GaussianFallback in
private theorem dilation_bound {N : ℕ} (γ : FiniteRankRDM N) {q : ℝ} (s : ℝ) (hs : 0 < s)
    (hC : s*m1Alpha + s⁻¹*s⁻¹*(1142348478/1000000000-m1Alpha) ≤ q) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal (q : ℝ) * extendedDensityMoment γ := by
  have hp (i : Fin 4) : 0 < s*m1Widths i := mul_pos hs (by fin_cases i <;> norm_num [m1Widths])
  have ha : 0 < s*m1Alpha := mul_pos hs (by norm_num [m1Alpha])
  have hm := dilation_moment s hs m1Majorant m1Majorant_moment.1
  have hr (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) (u : ℝ) (hu : 0 < u) :
      2*t^3*(1/(2*u) + gaussMellinGram (fun i => s*m1Widths i)
        (fun l i => Real.sqrt s*m1GramC l i) 1 t u - s*m1Alpha/2*(1+t)) ≤
        s*m1Majorant (s*u) + t^7*(s*m1Majorant (s*(t*u))) := by
    rw [gram_dilation _ hs]
    have hb := mul_le_mul_of_nonneg_left (m1_certified_reduced t ht (s*u) (mul_pos hs hu)) hs.le
    rw [show t*(s*u) = s*(t*u) by ring] at hb
    convert! hb using 1
    · field_simp
    · ring
  have h := m1_gaussian_mellin_all_density_bound_ennreal γ ha _ hp
    (fun l i => Real.sqrt s*m1GramC l i) (fun u => s*m1Majorant (s*u))
    (fun u hu => mul_nonneg hs.le (m1Majorant_nonneg _ (mul_nonneg hs.le hu))) hm.1 hr
  refine h.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  rw [hm.2]
  apply le_trans _ hC
  have h0 := mul_le_mul_of_nonneg_left m1_certified_constant_bound (by positivity : 0 ≤ s⁻¹*s⁻¹)
  linarith only [h0]

/-- The smaller Gaussian subfamily gives an unconditional bound independent of rank. -/
theorem m1_gaussian_fallback_all_density_ennreal {N : ℕ} (γ : FiniteRankRDM N) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal (1141033081649/1000000000000 : ℝ) *
      extendedDensityMoment γ :=
  dilation_bound γ (966433/1000000) (by norm_num) (by norm_num [GaussianFallback.m1Alpha])

theorem m1_gaussian_fallback_countable_trace (γ : CountableFiniteTraceRDM) :
    countableExchangeMagnitude γ ≤ ENNReal.ofReal (1141033081649/1000000000000 : ℝ) *
      countableDensityMoment γ :=
  countable_trace_fatou γ fun m => m1_gaussian_fallback_all_density_ennreal (traceSection γ m)

end PerdewSunSchurPSD
