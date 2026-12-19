import Stage8N2Sharp.ScalarS54
import PerdewSunSchurPSD.SchurPSDL2Cost

open PerdewSunSchurPSD MeasureTheory
noncomputable section
namespace Stage8N2Sharp

def fluct (r a : ℝ) := a^2/r - r/3

theorem trial_nonneg {r : ℝ} (hr : 0 ≤ r) (a : ℝ) : 0 ≤ trial r a := by
  unfold trial
  positivity

theorem trial_eq {r a : ℝ} (ha : |a| ≤ r) :
    trial r a = r/4 + Real.sqrt 3/2*a + 3/4*(a^2/r) := by
  by_cases h : r = 0
  · have e : a = 0 := abs_nonpos_iff.mp (ha.trans_eq h)
    simp [h,e,trial]
  unfold trial
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem trial_le {r a : ℝ} (ha : |a| ≤ r) : trial r a ≤ 3*r := by
  have hr := (abs_nonneg _).trans ha
  rw [trial_eq ha]
  have h : a^2/r ≤ r := by
    rcases hr.eq_or_lt with e|hp
    · simp [← e]
    rw [div_le_iff₀ hp]
    nlinarith [sq_abs a,pow_le_pow_left₀ (abs_nonneg _) ha 2]
  have hs := Real.sqrt_nonneg (3:ℝ)
  nlinarith [mul_le_mul (show Real.sqrt 3 ≤ 2 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
    ha (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
    mul_le_mul_of_nonneg_left (le_abs_self a) hs]

theorem trial_mass (ρ a : Space → ℝ) (ha : ∀ x, |a x| ≤ ρ x)
    (hi : Integrable ρ) (hai : Integrable a) (hs : Integrable fun x => a x^2/ρ x)
    (hm : ∫ x, ρ x = 2) (ham : ∫ x, a x = 0) (hsm : ∫ x, a x^2/ρ x = 2/3) :
    (∫ x, trial (ρ x) (a x)) = 1 := by
  simp_rw [fun x => trial_eq (ha x)]
  rw [integral_add (f := fun x => ρ x / 4 + Real.sqrt 3 / 2 * a x)
      ((hi.div_const 4).add (hai.const_mul (Real.sqrt 3/2))) (hs.const_mul (3/4)),
    integral_add (hi.div_const _) (hai.const_mul _),integral_div,integral_const_mul,
    integral_const_mul,hm,ham,hsm]
  ring

private theorem decomp {r a : ℝ} (ha : |a| ≤ r) :
    trial r a = r/2 + 3/4*fluct r a + Real.sqrt 3/2*a := by
  rw [trial_eq ha,fluct]
  ring

private theorem product {r s a b : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ s) (k : ℝ) :
    k*(trial r a*trial s b) + k*(trial r (-a)*trial s (-b)) =
    k*(r*s)/2 + 3/2*(k*(a*b)) + 9/8*(k*(fluct r a*fluct s b)) +
    3/4*k*r*fluct s b + 3/4*k*s*fluct r a := by
  rw [decomp ha,decomp hb,decomp (show |-a| ≤ r by rwa [abs_neg]),
    decomp (show |-b| ≤ s by rwa [abs_neg])]
  simp only [fluct,neg_sq]
  linear_combination k*a*b/2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

theorem products {r s : ℝ} {a b : Fin 3 → ℝ} (k : ℝ)
    (ha : ∀ i, |a i| ≤ r) (hb : ∀ i, |b i| ≤ s)
    (ea : ∑ i, fluct r (a i) = 0) (eb : ∑ i, fluct s (b i) = 0) :
    ∑ i, (k*(trial r (a i)*trial s (b i)) + k*(trial r (-a i)*trial s (-b i))) =
      3/2*(k*(r*s)) + 3/2*(∑ i, k*(a i*b i)) +
        9/8*(∑ i, k*(fluct r (a i)*fluct s (b i))) := by
  simp_rw [fun i => product (ha i) (hb i) k,Finset.sum_add_distrib,← Finset.mul_sum,ea,eb]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem dominated_moment {ρ f : Space → ℝ} (hi : Integrable fun x => ρ x^(4/3:ℝ))
    (hn : ∀ x, 0 ≤ ρ x) (hf : Integrable f) (h : ∀ x, |f x| ≤ 3*ρ x) :
    Integrable (fun x => |f x|^(4/3:ℝ)) := by
  have hc : Continuous (fun x : ℝ => x^(4/3:ℝ)) := Real.continuous_rpow_const (by norm_num)
  refine (hi.const_mul ((3:ℝ)^(4/3:ℝ))).mono'
    (hc.comp_aestronglyMeasurable hf.abs.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity),← Real.mul_rpow (by norm_num) (hn x)]
  exact Real.rpow_le_rpow (abs_nonneg _) (h x) (by norm_num)

end Stage8N2Sharp
