import Stage7CClosure.SignedBatches

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6

def RemainingInterior7C4 : Prop := Signed.Remaining Signed.plans

theorem signed_interior : ∀ p ∈ Signed.plans, ∀ z ∈ Signed.picked p, LeafBound z :=
  Signed.certified Signed.plans_eq Signed.checked

theorem refined_of_7c4 (h : RemainingInterior7C4) : RemainingInterior7C3 :=
  Signed.reduce Signed.plans_eq signed_interior h

theorem bridge_of_7c4 (h : RemainingInterior7C4) :
    S7BridgeOK certificate spec profile (windows.map panel) C :=
  bridge_of_refined (refined_of_7c4 h)

variable {N : ℕ}

theorem exchange_of_7c4 (h : RemainingInterior7C4) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) :=
  exchange_of_refined (refined_of_7c4 h) γ hρ

theorem unpolarized_of_7c4 (h : RemainingInterior7C4) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) :=
  unpolarized_of_refined (refined_of_7c4 h) γ hρ

end Stage7C
