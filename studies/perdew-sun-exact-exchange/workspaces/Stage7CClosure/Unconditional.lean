import Stage7CClosure.Sign80Batches
import Stage7CClosure.Reduced7C11

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem remaining_sign_unconditional : RemainingSign7C11 := by
  have solved := Sign80.certified
  intro z hz
  obtain ⟨r,hr,hz,_⟩ := hz
  exact solved r hr (Sign.region_planned hr) z ((Dyad.row_partition r.plan.1.1 z).mpr (.inr hz))

theorem bridge_unconditional : ∀ b ∈ spec.bands, BandNonpos b :=
  bridge_of_7c11 remaining_sign_unconditional

theorem reduced_slice_unconditional :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
      kernelResidual spec.alpha (complexOffDiagKernel certificate) t u ≤
        profile u / u + t ^ 7 * (profile (t * u) / (t * u)) :=
  reduced_slice_of_7c11 remaining_sign_unconditional

variable {N : ℕ}

theorem extended_exchange_unconditional (γ : FiniteRankRDM N) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal C * extendedDensityMoment γ :=
  extended_exchange_of_7c11 remaining_sign_unconditional γ

/-- The spin scaling law also holds for infinite density moments. -/
theorem extended_unpolarized_unconditional (γ : FiniteRankRDM N) :
    2 * extendedExchangeMagnitude γ ≤ ENNReal.ofReal (C / 2 ^ (1 / 3 : ℝ)) *
      ∫⁻ x, ENNReal.ofReal ((2 * density γ x) ^ (4 / 3 : ℝ)) := by
  have h (x : Space) : (2 * density γ x) ^ (4 / 3 : ℝ) =
      (2 * 2 ^ (1 / 3 : ℝ)) * density γ x ^ (4 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (density_nonneg γ x),
      show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one]
  have k : (0:ℝ) ≤ 2 * 2 ^ (1 / 3 : ℝ) := by positivity
  have hc : 0 ≤ C := by unfold C; positivity
  simp_rw [h, ENNReal.ofReal_mul k]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg hc (by positivity)),
    show C / 2 ^ (1 / 3 : ℝ) * (2 * 2 ^ (1 / 3 : ℝ)) = 2 * C by field_simp,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  simpa [extendedDensityMoment] using mul_le_mul_of_nonneg_left (extended_exchange_unconditional γ)
    (show (0 : ENNReal) ≤ 2 from bot_le)

theorem exchange_unconditional (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) :=
  exchange_of_7c11 remaining_sign_unconditional γ hρ

theorem unpolarized_unconditional (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) :=
  unpolarized_of_7c11 remaining_sign_unconditional γ hρ

end Stage7C

#print axioms Stage7C.Sign80.certified
#print axioms Stage7C.remaining_sign_unconditional
#print axioms Stage7C.bridge_unconditional
#print axioms Stage7C.reduced_slice_unconditional
#print axioms Stage7C.extended_exchange_unconditional
#print axioms Stage7C.extended_unpolarized_unconditional
#print axioms Stage7C.exchange_unconditional
#print axioms Stage7C.unpolarized_unconditional
