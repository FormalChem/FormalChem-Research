import Stage7CClosure.PhaseClaims
import Stage7CClosure.Reduced7C8

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6

def RemainingInterior7C10 : Prop :=
  ∀ p ∈ Signed.plans, p ∉ Factored.completed.map Prod.fst → p ∉ Full.completed →
    p ∉ General.completed → p ∉ Adaptive.completed →
    ∀ z ∈ Dyad.selected false p.1.1, z ∈ Dyad.outstanding p.1 → z ∈ Signed.pending p →
      z ∉ Phase.Vector.completed → LeafBound z

theorem adaptive_of_7c10 (h : RemainingInterior7C10) : RemainingInterior7C8 := by
  intro p hp hf hx hg ha z hz ho hu
  by_cases hc : z ∈ Phase.Vector.completed
  · exact Phase.Vector.certified z hc
  · exact h p hp hf hx hg ha z hz ho hu hc

theorem bridge_of_7c10 (h : RemainingInterior7C10) :
    S7BridgeOK certificate spec profile (windows.map panel) C :=
  bridge_of_7c8 (adaptive_of_7c10 h)

variable {N : ℕ}

theorem exchange_of_7c10 (h : RemainingInterior7C10) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) :=
  exchange_of_7c8 (adaptive_of_7c10 h) γ hρ

theorem unpolarized_of_7c10 (h : RemainingInterior7C10) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) :=
  unpolarized_of_7c8 (adaptive_of_7c10 h) γ hρ

end Stage7C

#print axioms Stage7C.Phase.Vector.certified
#print axioms Stage7C.bridge_of_7c10
#print axioms Stage7C.exchange_of_7c10
#print axioms Stage7C.unpolarized_of_7c10
