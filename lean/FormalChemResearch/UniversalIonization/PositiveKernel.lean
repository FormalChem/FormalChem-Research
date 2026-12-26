module

public import FormalChemResearch.UniversalIonization.Secant

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization.Certificate
open Real MeasureTheory

def kernel (d : Data) (t : ℝ) :=
  (1-(d.κ : ℝ))/2 * exp |t| - d.κ/2 * exp (-|t|) + 1/2 * exp (-d.b*|t|)

theorem harmonic_abs (xs : Modes) (u : ℝ) : harmonic |u| xs = harmonic u xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨c,w⟩ := p
    simp only [harmonic, ih]
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, cos_neg]

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem cos_integrable (w t : ℝ) : Integrable (fun x => cos (w*(t-x))) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one (w*(t-x)))

theorem cos_average (w t : ℝ) :
    (∫ x, cos (w*(t-x)) ∂μ) =
      cos (w*t) * (∫ x, cos (w*x) ∂μ) + sin (w*t) * (∫ x, sin (w*x) ∂μ) := by
  simp_rw [mul_sub, cos_sub]
  have hc : Integrable (fun x => cos (w*x)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one (w*x))
  have hs : Integrable (fun x => sin (w*x)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => by simpa using Real.abs_sin_le_one (w*x))
  rw [integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul]

theorem harmonic_integrable (xs : Modes) (t : ℝ) :
    Integrable (fun x => harmonic (t-x) xs) μ := by
  induction xs with
  | nil => exact integrable_const _
  | cons p xs ih =>
    obtain ⟨c,w⟩ := p
    exact ((cos_integrable μ w t).const_mul (c : ℝ)).add ih

theorem harmonic_positive (xs : Modes) (h : ∀ p ∈ xs, 0 ≤ p.1) :
    Integrable (fun t => ∫ x, harmonic (t-x) xs ∂μ) μ ∧
    0 ≤ ∫ t, ∫ x, harmonic (t-x) xs ∂μ ∂μ := by
  induction xs with
  | nil => simp [harmonic]
  | cons p xs ih =>
    obtain ⟨c,w⟩ := p
    obtain ⟨hi, hp⟩ := ih (fun p hx => h p (List.mem_cons_of_mem _ hx))
    have hc : (0:ℝ) ≤ c := by exact_mod_cast h (c,w) (List.mem_cons_self ..)
    have ic : Integrable (fun x => cos (w*x)) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one (w*x))
    have is : Integrable (fun x => sin (w*x)) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun x => by simpa using Real.abs_sin_le_one (w*x))
    have eq (t : ℝ) : (∫ x, harmonic (t-x) ((c,w)::xs) ∂μ) =
        c * (cos (w*t)*(∫ x, cos (w*x) ∂μ) + sin (w*t)*(∫ x, sin (w*x) ∂μ)) +
        ∫ x, harmonic (t-x) xs ∂μ := by
      simp only [harmonic]
      rw [integral_add ((cos_integrable μ w t).const_mul _) (harmonic_integrable μ xs t),
        integral_const_mul, cos_average]
    simp_rw [eq]
    have ia := ic.mul_const (∫ x, cos (w*x) ∂μ)
    have ib := is.mul_const (∫ x, sin (w*x) ∂μ)
    have ij := (ia.add ib).const_mul (c : ℝ)
    simp only [Pi.add_apply] at ij
    refine ⟨ij.add hi, ?_⟩
    rw [integral_add ij hi, integral_const_mul, integral_add ia ib,
      integral_mul_const, integral_mul_const]
    exact add_nonneg (mul_nonneg hc (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))) hp

theorem kernel_nonneg {d : Data} (h : ∀ u, 0 ≤ u → 0 ≤ witness d u)
    (hc : ∀ p ∈ d.modes, 0 ≤ p.1)
    (hi : ∀ t, Integrable (fun x => kernel d (t-x)) μ)
    (hj : Integrable (fun t => ∫ x, kernel d (t-x) ∂μ) μ) :
    0 ≤ ∫ t, ∫ x, kernel d (t-x) ∂μ ∂μ := by
  obtain ⟨ha,hb⟩ := harmonic_positive μ _ hc
  refine hb.trans (integral_mono ha hj fun t => integral_mono
    (harmonic_integrable μ _ _) (hi t) fun x => ?_)
  have he := h |t-x| (abs_nonneg _)
  rw [witness, harmonic_abs] at he
  exact sub_nonneg.mp he

end UniversalIonization.Certificate
