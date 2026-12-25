module

public import FormalChemResearch.UniversalIonization.Filling
public import FormalChemResearch.UniversalIonization.Layers

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization

open MeasureTheory

/-- Cumulative mass and energy comparison for the filled trial. -/
structure FilledTrial (m : ℝ → ℝ) (N x r : ℝ) where
  M : ℝ → ℝ
  retained : ℝ
  lower : m r ≤ retained
  upper : retained ≤ x^42
  cap : ∀ u, M u ≤ x^42
  mono : Monotone M
  inside : ∀ u, u < r → M u = m u
  matched : M r = m r
  outside : ∀ u, 6*r/5 ≤ u → M u = x^42
  integrable : Integrable (loss m M (x^42))
  energy : (∫ u, loss m M (x^42) u)/2 ≤ 8*x^77 + Real.pi^2*N/(8*(r/100)^2) +
    (x^42-retained)*(154*x^28/r^2)

theorem filled_cost {m : ℝ → ℝ} {N x r s : ℝ} (hn : 0 ≤ N) (hN : N ≤ 2*x^42)
    (hr : 0 < r) (t : FilledTrial m N x r) (hs : LayerTest m (x^42) r s) :
    s ≤ 2*(8*x^77+(25000*x^42+154*x^28*(x^42-m r))/r^2)+(x^42-m r)^2/(6*r) := by
  obtain ⟨g, hg, hv, h0, hle⟩ := hs
  obtain ⟨ir, er⟩ := tail_integral hr
  obtain ⟨iw, ew⟩ := tail_integral (show 0 < 6*r/5 by positivity)
  have hi := (ir.sub iw).const_mul ((x^42-m r)^2)
  simp only [Pi.sub_apply] at hi
  have hpt (u : ℝ) : g u - (x^42-m r)^2*(tail r u - tail (6*r/5) u) ≤
      loss m t.M (x^42) u := by
    by_cases hu : r ≤ u
    · by_cases hw : 6*r/5 ≤ u
      · simpa [loss, t.outside u hw, tail, hu, hw] using hle u hu
      · have hh := t.mono hu
        rw [t.matched] at hh
        have hp := pow_le_pow_left₀ (sub_nonneg.mpr (t.cap u))
          (sub_le_sub_left hh (x^42)) 2
        simp only [loss, tail, ite_eq_left hu, ite_eq_right hw, sub_zero, ← mul_div_assoc,
          mul_one, sub_div]
        exact sub_le_sub (hle u hu) (div_le_div_of_nonneg_right hp (sq_nonneg _))
    · simp [tail, hu, show ¬ 6*r/5 ≤ u by linarith, loss,
        t.inside u (lt_of_not_ge hu), h0 u (lt_of_not_ge hu)]
  have h := integral_mono (hg.sub hi) t.integrable hpt
  simp only [Pi.sub_apply] at h
  rw [integral_sub hg hi, integral_const_mul, integral_sub ir iw, hv, er, ew] at h
  have hπ : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hl : Real.pi^2*N/(8*(r/100)^2) ≤ 25000*x^42/r^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hπ hn, hN]
  have hf := mul_le_mul_of_nonneg_right (sub_le_sub_left t.lower (x^42))
    (by positivity : 0 ≤ 154*x^28/r^2)
  rw [show 1/r-1/(6*r/5) = 1/(6*r) by ring] at h
  have he := t.energy
  simp only [div_eq_mul_inv] at h he hl hf ⊢
  linarith only [h, he, hl, hf]

end UniversalIonization
