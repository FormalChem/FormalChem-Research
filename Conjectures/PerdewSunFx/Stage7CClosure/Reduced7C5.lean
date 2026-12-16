import Stage7CClosure.FactoredBatches
import Stage7CClosure.Reduced7C4

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6

/-- The three existing masks still apply on every unfinished band. -/
def RemainingInterior7C5 : Prop :=
  ∀ p ∈ Signed.plans, p ∉ Factored.completed.map Prod.fst →
    ∀ z ∈ Dyad.selected false p.1.1, z ∈ Dyad.outstanding p.1 → z ∈ Signed.pending p → LeafBound z

theorem factored_interior :
    ∀ p ∈ Signed.plans, p ∈ Factored.completed.map Prod.fst →
      ∀ z ∈ (band p.1.1.1).boxes, LeafBound z := by
  intro p hp hd
  obtain ⟨⟨s,r⟩,hr,rfl⟩ := List.mem_map.mp hd
  have he : s.1 ∈ Dyad.refinedRows := Signed.plans_eq ▸ List.mem_map_of_mem hp
  exact Factored.complete (Factored.all_done (s,r) hr) he (signed_interior s hp)

theorem signed_of_7c5 (h : RemainingInterior7C5) : RemainingInterior7C4 := by
  intro p hp z hz ho hu
  by_cases hd : p ∈ Factored.completed.map Prod.fst
  · exact factored_interior p hp hd z ((Dyad.row_partition p.1.1 z).mpr (.inr hz))
  · exact h p hp hd z hz ho hu

theorem bridge_of_7c5 (h : RemainingInterior7C5) :
    S7BridgeOK certificate spec profile (windows.map panel) C :=
  bridge_of_7c4 (signed_of_7c5 h)

variable {N : ℕ}

theorem exchange_of_7c5 (h : RemainingInterior7C5) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) :=
  exchange_of_7c4 (signed_of_7c5 h) γ hρ

theorem unpolarized_of_7c5 (h : RemainingInterior7C5) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) :=
  unpolarized_of_7c4 (signed_of_7c5 h) γ hρ

end Stage7C
