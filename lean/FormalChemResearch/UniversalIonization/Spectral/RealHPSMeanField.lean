module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPSCutoff
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSSmearing

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open MeasureTheory OAI.CoulombAtom

attribute [local irreducible] graphComponent fermionGraph

set_option maxHeartbeats 650000 in
/-- Move the diagonal term to the left before integrating. Both sides then
involve just one weight, and the common denominator is strictly positive. -/
private theorem hpsMeanfield_integrated {N : ℕ} (F : fermionGraph N) (k : ℕ)
    (hd : 0 < hpsDenominator F k) {a b c : ℝ}
    (h : ∀ᵐ x : Configuration N, a * hpsMoment (69 / 20) x ≤
      b * hpsPair (89 / 20) x + c * hpsMoment (69 / 20) x) :
    a ≤ b * hpsRatio (cutState F k) + c := by
  unfold hpsDenominator at hd
  unfold hpsRatio
  rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ hd]
  unfold hpsMomentAt hpsPairAt weightedMass
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae
    ((hpsMoment_integrable (by norm_num : (0 : ℝ) ≤ 69 / 20) F k σ).const_mul (a - c))
    ((hpsPair_integrable (by norm_num : (0 : ℝ) ≤ 89 / 20) F k σ).const_mul b) ?_
  filter_upwards [h] with x hx
  rw [← mul_assoc, ← mul_assoc, sub_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hx) (sq_nonneg _)

/-- The mean-field estimate holds for every admissible smearing radius
with the same cutoff state and interaction ratio. -/
theorem real_hps_meanfield {N : ℕ} (hN : 1 ≤ N)
    (F : OAI.CoulombAtom.fermionGraph N) (k : ℕ)
    (hd : 0 < hpsDenominator F k) :
    ∀ r : ℝ, 0 < r → r ≤ 1 / 3 →
      (AtomicIonization.Universal.beta3D (89 / 20)).toReal * (N : ℝ) ≤
        (1 + (184147 / 80000 : ℝ) * r ^ 2) * hpsRatio (cutState F k) +
        (1 + (89 / 60 : ℝ) * r ^ 2) / r := by
  intro r hr hr1
  apply hpsMeanfield_integrated F k hd
  filter_upwards [configuration_ae_nonsingular N] with x hx
  exact hpsMeanfield_pointwise hN hx.1 hx.2 hr hr1

end AtomicIonization.Unconditional
