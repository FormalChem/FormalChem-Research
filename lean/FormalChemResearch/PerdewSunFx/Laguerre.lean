module

public import FormalChemResearch.PerdewSunFx.Family
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Polynomial MeasureTheory Real Set Envelope Reciprocal
open scoped ENNReal

noncomputable section

/-- Lⱼ⁽³⁾(2z) in the monomial basis. -/
@[expose] def basis (j : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (j+1), C (((j+3).choose (j-k) : ℝ) / k.factorial) * (-2*X)^k

@[expose] def expansion (r : Row) : ℝ[X] :=
  ∑ j : Fin 128, C ((r.coefficients[j.val]?.getD 0 : ℤ) / (10^22:ℝ)) * basis j

@[expose] def shape (r : Row) : ℝ[X] := X^2 * expansion r

@[expose] def orbital (r : Row) (z : ℝ) := z * exp (-z) * (expansion r).eval z

theorem decay (p : ℝ[X]) :
    IntegrableOn (fun t => p.eval t * exp (-t)) (Ioi 0) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |p.eval t * exp (-t)| ≤ B := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨hi,m,hm,hp⟩ := hp
    obtain ⟨hj,n,hn,hq⟩ := hq
    simp only [eval_add,add_mul]
    exact ⟨hi.add hj,m+n,add_nonneg hm hn,fun t ht =>
      (abs_add_le _ _).trans (add_le_add (hp t ht) (hq t ht))⟩
  | monomial n c =>
    have hi := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := n)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one
    simp only [Real.rpow_natCast, Real.rpow_one] at hi
    simp only [eval_monomial,mul_assoc]
    refine ⟨hi.const_mul c, |c| * (n.factorial:ℝ), by positivity, ?_⟩
    intro t ht
    rw [abs_mul, abs_of_nonneg (show 0 ≤ t^n*exp (-t) by positivity), exp_neg,
      ← div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [div_le_iff₀ (exp_pos t),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp (pow_div_factorial_le_exp t ht n)

@[expose] def spectralWindow (r : Row) : Window :=
  let p := shape r
  let f := fun z => p.eval z * exp (-z)
  let h := decay p
  { f := (Ioi 0).indicator (fun t => f ((1/6)*t))
    bound := h.2.choose
    measurable := Measurable.indicator (by unfold f; fun_prop) measurableSet_Ioi
    zero := by simp
    bounded := by
      intro x
      by_cases hx : x ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem hx]
        exact h.2.choose_spec.2 _ (mul_nonneg (by norm_num) hx.le)
      · rw [indicator_of_notMem hx,abs_zero]
        exact h.2.choose_spec.1
    integrable := (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num : (0:ℝ) < 1/6)).mpr
        (by rw [mul_zero]; exact h.1)) }

theorem window_value (r : Row) (t : ℝ) (ht : 0 < t) :
    (spectralWindow r).f t = (t / 6) * orbital r (t / 6) := by
  simp only [spectralWindow, indicator_of_mem (mem_Ioi.mpr ht), shape, eval_mul, eval_pow,
    eval_X, orbital, show (1/6:ℝ)*t = t/6 by ring]
  ring

/-- Each summand in the physical ordered chart, with the Fourier frequency
changed to the Laguerre coordinate z. -/
theorem correction_integral (r : Row) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let a := y/(x+y)
    let b := x/(x+y)
    let w := 6*x*y/(x+y)
    (spectralWindow r).correction y x =
      ∫ z in Ioi (0:ℝ), z * (a * orbital r (a*z)) * (b * orbital r (b*z)) * sin (w*z) := by
  intro a b w
  have hw : 0 < w := by unfold w; positivity
  let F := fun t : ℝ => (spectralWindow r).f (t/y) * (spectralWindow r).f (t/x) * sinc t
  have eq : (Ioi (0:ℝ)).indicator F = F := by
    funext t
    by_cases ht : 0 < t
    · exact indicator_of_mem ht F
    rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht)]
    have he : t/y ∉ Ioi (0:ℝ) := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) hy.le)
    simp [F,spectralWindow,he]
  change (∫ t, F t) = _
  have e := integral_comp_mul_left_Ioi F 0 hw
  have ei : (∫ x in Ioi (0:ℝ), F x) = ∫ x, F x := by rw [← integral_indicator measurableSet_Ioi,eq]
  rw [mul_zero, smul_eq_mul,ei] at e
  rw [← mul_inv_cancel_left₀ hw.ne' (∫ t, F t), ← e, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have hp : 0 < z := hz
  dsimp only [F]
  rw [window_value r _ (by positivity), window_value r _ (by positivity),
    sinc_of_ne_zero (by positivity),
    show w*z/y/6 = b*z by unfold w b; field_simp,
    show w*z/x/6 = a*z by unfold w a; field_simp]
  field_simp

@[expose] def G := superpose spectralWindow Row.weight (10^29) factors

theorem correction_positive : PositiveCorrection alpha G :=
  superpose_positive _ _ _ _ (by unfold alpha; positivity)

theorem correction_symmetric (x y : ℝ) : G x y = G y x :=
  superpose_symm _ _ _ _ x y

theorem exchange_of_control_inequality
    (h : ∀ x y, 0 < x → x ≤ y →
      2*x^3*y^3*(1 + G y x - x - y) ≤ x^6*g x + y^6*g y) :
    ExchangeBound (ENNReal.ofReal budget) := by
  rw [budget, ← profile_integral.2]
  intro n u ν hp
  exact exchange_of_control (by unfold alpha; positivity) g G
    (witness_nonneg (by unfold tailCap; positivity) _ _)
    (witness_meas _ _ _) profile_integral.1 correction_symmetric h correction_positive u ν hp

end
end FormalChemResearch.PerdewSunFx.D128
