import Stage7CClosure.PhaseReduction
import Stage7CClosure.Reduced7C8

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6

/-- The open obligations are finite signed panel checks and their coverage.
The already checked rows of the preceding stages are reused verbatim. -/
def RemainingInterior7C9 : Prop :=
  ∀ p ∈ Signed.plans, p ∉ Factored.completed.map Prod.fst → p ∉ Full.completed →
    p ∉ General.completed → p ∉ Adaptive.completed → Phase.Covered p

theorem adaptive_of_7c9 (h : RemainingInterior7C9) : RemainingInterior7C8 := by
  intro p hp hf hx hg ha
  exact Phase.of_covered hp (h p hp hf hx hg ha)

theorem bridge_of_7c9 (h : RemainingInterior7C9) :
    S7BridgeOK certificate spec profile (windows.map panel) C :=
  bridge_of_7c8 (adaptive_of_7c9 h)

variable {N : ℕ}

theorem exchange_of_7c9 (h : RemainingInterior7C9) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) :=
  exchange_of_7c8 (adaptive_of_7c9 h) γ hρ

theorem unpolarized_of_7c9 (h : RemainingInterior7C9) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) :=
  unpolarized_of_7c8 (adaptive_of_7c9 h) γ hρ

end Stage7C

#print axioms Stage7C.bridge_of_7c9
#print axioms Stage7C.exchange_of_7c9
#print axioms Stage7C.unpolarized_of_7c9
