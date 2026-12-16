import Stage7CClosure.FullBatches
import Stage7CClosure.Reduced7C5

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6

def RemainingInterior7C6 : Prop :=
  ∀ p ∈ Signed.plans, p ∉ Factored.completed.map Prod.fst → p ∉ Full.completed →
    ∀ z ∈ Dyad.selected false p.1.1, z ∈ Dyad.outstanding p.1 → z ∈ Signed.pending p → LeafBound z

theorem full_interior :
    ∀ p ∈ Signed.plans, p ∈ Full.completed →
      ∀ z ∈ (band p.1.1.1).boxes, LeafBound z := by
  intro p hp hd
  have he : p.1 ∈ Dyad.refinedRows := Signed.plans_eq ▸ List.mem_map_of_mem hp
  exact Full.all_complete p hd he (signed_interior p hp)

theorem factored_of_7c6 (h : RemainingInterior7C6) : RemainingInterior7C5 := by
  intro p hp hf z hz ho hu
  by_cases hd : p ∈ Full.completed
  · exact full_interior p hp hd z ((Dyad.row_partition p.1.1 z).mpr (.inr hz))
  · exact h p hp hf hd z hz ho hu

theorem bridge_of_7c6 (h : RemainingInterior7C6) :
    S7BridgeOK certificate spec profile (windows.map panel) C :=
  bridge_of_7c5 (factored_of_7c6 h)

variable {N : ℕ}

theorem exchange_of_7c6 (h : RemainingInterior7C6) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) :=
  exchange_of_7c5 (factored_of_7c6 h) γ hρ

theorem unpolarized_of_7c6 (h : RemainingInterior7C6) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) :=
  unpolarized_of_7c5 (factored_of_7c6 h) γ hρ

end Stage7C
