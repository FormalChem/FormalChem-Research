import Stage7CClosure.SignPrefix
import Stage7CClosure.SignRemainder
import Stage7CClosure.Reduced7C10

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- The remaining obligation only concerns cells below the certified
exterior thresholds that have no earlier enclosure or local sign proof. -/
def RemainingSign7C11 : Prop :=
  ∀ z, Sign.Pending Phase.Vector.completed z → LeafNonpos z

/-- This localization has no remaining sign assumption. -/
theorem reduced_slice_or_pending {t u : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hu : 0 < u) :
    kernelResidual spec.alpha (complexOffDiagKernel certificate) t u ≤
      profile u / u + t ^ 7 * (profile (t * u) / (t * u)) ∨
    ∃ z, Sign.Pending Phase.Vector.completed z ∧
      t ∈ Set.Ioc (z.ta : ℝ) z.tb ∧ u ∈ Set.Ioc (z.uc : ℝ) z.ud :=
  Sign.slice_or_pending Sign.initial_complete Phase.Vector.certified ht hu

/-- Bridge from the pending sign obligations to bandwise nonpositivity.
This conclusion only concerns the sign of the scaled residual. -/
theorem bridge_of_7c11 (h : RemainingSign7C11) : ∀ b ∈ spec.bands, BandNonpos b := by
  intro b hb
  refine bandNonpos_of_leaves hb ?_
  intro z hz
  exact (Sign.classify Sign.initial_complete Phase.Vector.certified hb hz).elim id (h z)

theorem reduced_slice_of_7c11 (h : RemainingSign7C11) :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
      kernelResidual spec.alpha (complexOffDiagKernel certificate) t u ≤
        profile u / u + t ^ 7 * (profile (t * u) / (t * u)) :=
  reduced_slice_of_sign (bridge_of_7c11 h)

/-- The remaining cell obligations cost exactly the reduced slice. -/
theorem remaining_sign_iff_slice : RemainingSign7C11 ↔ ReducedSlice := by
  refine ⟨reduced_slice_of_7c11, ?_⟩
  intro h z hz
  obtain ⟨b,hb,hz⟩ := hz.in_band
  exact h.leaf hb hz

variable {N : ℕ}

theorem extended_exchange_of_7c11 (h : RemainingSign7C11) (γ : FiniteRankRDM N) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal C * extendedDensityMoment γ :=
  extended_exchange_of_slice (reduced_slice_of_7c11 h) γ

theorem exchange_of_7c11 (h : RemainingSign7C11) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) :=
  exchange_of_slice (reduced_slice_of_7c11 h) γ hρ

theorem unpolarized_of_7c11 (h : RemainingSign7C11) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) :=
  unpolarized_of_slice (reduced_slice_of_7c11 h) γ hρ

end Stage7C

#print axioms Stage7C.Sign.all_complete
#print axioms Stage7C.Sign.regions_ok
#print axioms Stage7C.reduced_slice_or_pending
#print axioms Stage7C.remaining_sign_iff_slice
#print axioms Stage7C.Sign.exterior_leaf
#print axioms Stage7C.bridge_of_7c11
#print axioms Stage7C.reduced_slice_of_7c11
#print axioms Stage7C.extended_exchange_of_7c11
#print axioms Stage7C.exchange_of_7c11
#print axioms Stage7C.unpolarized_of_7c11
