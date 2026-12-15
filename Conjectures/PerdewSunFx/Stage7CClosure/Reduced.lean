import Stage7CClosure.RefinedBridge
import Stage7CClosure.RefinedBatches

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6 Dyad

def RemainingInterior7C3 : Prop := Unresolved refinedRows

theorem refined_interior : ∀ p ∈ refinedRows, ∀ z ∈ newlySelected p, LeafBound z :=
  new_certificates rows_eq refined_all

theorem remaining_of_refined (h : RemainingInterior7C3) : RemainingInterior :=
  combine_passes rows_eq refined_interior h

theorem bridge_of_refined (h : RemainingInterior7C3) :
    S7BridgeOK certificate spec profile (windows.map panel) C :=
  bridge_of_remaining (remaining_of_refined h)

variable {N : ℕ}

theorem exchange_of_refined (h : RemainingInterior7C3) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) :=
  exchange_of_remaining (remaining_of_refined h) γ hρ

theorem unpolarized_of_refined (h : RemainingInterior7C3) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) :=
  unpolarized_of_remaining (remaining_of_refined h) γ hρ

end Stage7C
