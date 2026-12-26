module

public import FormalChemResearch.UniversalIonization.Coulomb

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization


open MeasureTheory

theorem removed_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ σ : X → ℝ} (hρ : Integrable ρ μ) (hσ : Integrable σ μ)
    (h : σ ≤ᵐ[μ] ρ) (B : Set X) :
    0 ≤ (∫ x in B, ρ x ∂μ) - ∫ x in B, σ x ∂μ ∧
    (∫ x in B, ρ x ∂μ) - (∫ x in B, σ x ∂μ) ≤ (∫ x, ρ x ∂μ) - ∫ x, σ x ∂μ := by
  rw [← integral_sub hρ.integrableOn hσ.integrableOn, ← integral_sub hρ hσ]
  have hn : 0 ≤ᵐ[μ] ρ - σ := h.mono fun _ hx => sub_nonneg.mpr hx
  exact ⟨integral_nonneg_of_ae (ae_restrict_of_ae hn),
    setIntegral_le_integral (hρ.sub hσ) hn⟩

def tail (a u : ℝ) := if a ≤ u then 1 / u ^ 2 else 0

theorem layer_loss {m M : ℝ → ℝ} {a b w Z Δ u : ℝ}
    (hw : 0 < w) (hwa : w ≤ a / 2) (hb : b ≤ a)
    (hz : 0 ≤ Z) (hm : Monotone m) (he : m a = Z)
    (hM : 0 ≤ M u) (hl : 0 ≤ m u - M u) (hd : m u - M u ≤ Δ)
    (hin : u < b → M u = m u) (hout : b + w ≤ u → M u = Z) :
    (m (5*a) - Z) ^ 2 * tail (5*a) u - 2 * Z * Δ * (tail b u - tail (b+w) u) ≤
      ((Z - m u) ^ 2 - (Z - M u) ^ 2) / u ^ 2 := by
  by_cases h : b ≤ u
  · by_cases k : b + w ≤ u
    · simp only [tail, ite_eq_left h, ite_eq_left k, sub_self, mul_zero, sub_zero, hout k,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      split
      · rename_i hu
        rw [← mul_div_assoc, mul_one, sub_sq_comm Z]
        have hp : Z ≤ m (5*a) := he ▸ hm (show a ≤ 5*a by linarith)
        gcongr
        exact hm hu
      · simp; positivity
    · simp only [tail, ite_eq_right (show ¬ 5*a ≤ u by linarith), ite_eq_left h, ite_eq_right k,
        mul_zero, sub_zero, zero_sub, ← mul_div_assoc, mul_one, ← neg_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [mul_nonneg hz (sub_nonneg.mpr hd),
        mul_nonneg hl (show 0 ≤ m u + M u by linarith)]
  · simp [tail, h, show ¬ 5*a ≤ u by linarith, show ¬ b+w ≤ u by linarith,
      hin (lt_of_not_ge h)]

theorem transition_cost {a b w c : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hwa : w ≤ a / 2) (hb : a - w ≤ b) (hc : 0 ≤ c) :
    c / 2 * (1 / b - 1 / (b+w)) ≤ c * w / a ^ 2 := by
  have h : 0 < b := by linarith
  have hp := mul_le_mul (show a/2 ≤ b by linarith) (show a ≤ b+w by linarith) ha.le h.le
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hc hw.le) (sub_nonneg.mpr hp)]

theorem near_bound {v y Δ : ℝ} (hy : 0 ≤ y)
    (hv : v ^ 2 ≤ 800 * y ^ 2 + 84 * y ^ 2 + 5 / 3 * y * Δ)
    (he : Δ ≤ v + 126 * y) : Δ ≤ 160 * y := by
  by_contra! h
  have hs : 0 < v - 34 * y := by linarith
  nlinarith only [sq_pos_of_pos hs, mul_le_mul_of_nonneg_left he hy,
    mul_nonneg hy hs.le, sq_nonneg y, hv]

end UniversalIonization
