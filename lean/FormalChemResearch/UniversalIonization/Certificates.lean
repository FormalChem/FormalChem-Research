module

public import FormalChemResearch.UniversalIonization.Moments
public import FormalChemResearch.UniversalIonization.Bound1
public import FormalChemResearch.UniversalIonization.Bound2
public import FormalChemResearch.UniversalIonization.Bound3

public section
set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization.Certificate

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {r : X → ℝ}

theorem moment1 (hr : Measurable r) (hn : ∀ x, 0 ≤ r x) (hi : Integrable r μ)
    (hs : Integrable (fun x => r x ^ 2) μ) :
    91/100 * (∫ x, r x ^ 2 ∂μ) ≤ ∫ z, pair 1 r z ∂μ.prod μ := by
  have h := moment_bound hr hn hi hs positive1 valid1.k1 (k := 1) (by norm_num [data1]) witness1
  norm_num [data1] at h
  exact h

theorem moment2 (hr : Measurable r) (hn : ∀ x, 0 ≤ r x) (hi : Integrable r μ)
    (hs : Integrable (fun x => r x ^ 2) μ) :
    2297/2500 * (∫ x, r x ^ 2 ∂μ) ≤ ∫ z, pair 1 r z ∂μ.prod μ := by
  have h := moment_bound hr hn hi hs positive2 valid2.k1 (k := 1) (by norm_num [data2]) witness2
  norm_num [data2] at h
  exact h

theorem moment3 (hr : Measurable r) (hn : ∀ x, 0 ≤ r x) (hi : Integrable r μ)
    (hs : Integrable (fun x => r x ^ 2) μ) :
    4327/5000 * (∫ x, r x ^ 2 ∂μ) ≤ ∫ z, pair 2 r z ∂μ.prod μ := by
  have h := moment_bound hr hn hi hs positive3 valid3.k1 (k := 2) (by norm_num [data3]) witness3
  norm_num [data3] at h
  exact h

theorem quadratic_radial (hr : Measurable r) (hn : ∀ x, 0 ≤ r x) (hi : Integrable r μ) :
    4327/5000 * (∫ x, r x ∂μ) ≤
      ∫ z, (r z.1^2+r z.2^2)/(2*max (r z.1) (r z.2)) ∂μ.prod μ := by
  have hf : Integrable (fun x => Real.sqrt (r x)) μ := by
    apply ((integrable_const (1:ℝ)).add hi).mono' (by fun_prop)
    filter_upwards with x
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (hn x), hn x, sq_nonneg (Real.sqrt (r x)-1)]
  have hs : Integrable (fun x => Real.sqrt (r x)^2) μ := by
    simp_rw [Real.sq_sqrt (hn _)]
    exact hi
  have h := moment3 (by fun_prop) (fun x => Real.sqrt_nonneg (r x)) hf hs
  have e (z : X × X) : pair 2 (fun x => Real.sqrt (r x)) z =
      (r z.1^2+r z.2^2)/(2*max (r z.1) (r z.2)) := by
    have hm : max (Real.sqrt (r z.1)) (Real.sqrt (r z.2)) = Real.sqrt (max (r z.1) (r z.2)) :=
      (Real.sqrt_monotone.map_max ..).symm
    simp only [pair, hm, pow_add, Real.sq_sqrt (hn _),
      Real.sq_sqrt (le_max_of_le_left (hn z.1))]
    ring
  simp_rw [e, Real.sq_sqrt (hn _)] at h
  exact h

end UniversalIonization.Certificate
