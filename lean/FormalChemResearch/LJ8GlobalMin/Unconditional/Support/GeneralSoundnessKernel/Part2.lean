module

public import Mathlib
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Support.GeneralSoundnessKernel.Part1

@[expose] public section
set_option warningAsError false

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace GeneralSoundnessKernel
noncomputable section
variable {d N : ℕ}
section Energy
theorem vertex_deletion_energy_lower_bound (V : ℝ → ℝ) (X : Config d N)
    (S : Finset (Fin N)) (τ L : ℝ) (hV : ∀ r > 0, -1 ≤ V r)
    (hX : CollisionFree X) (hτ : τ < 1) (hL : L ≤ retainedEnergy V X S)
    (m : ℕ) (hm : m ≤ (weakIncidentPairs V X S τ).card) :
    L - (((incidentPairs S).card - m : ℕ) : ℝ) - τ * (m : ℝ) ≤ energy V X := by
  have hsubset : incidentPairs S ⊆ unorderedPairs N := Finset.filter_subset _ _
  have hincident := sum_ge_weak_count (incidentPairs S) (pairEnergy V X) τ hτ
    (fun p hp => pairEnergy_ge_neg_one V X hV hX p (hsubset hp)) m hm
  have hm' : m ≤ (incidentPairs S).card := hm.trans (Finset.card_filter_le _ _)
  have hsum : retainedEnergy V X S + (∑ p ∈ incidentPairs S, pairEnergy V X p) =
      energy V X :=
    Finset.sum_filter_add_sum_filter_not (unorderedPairs N)
      (fun p => p.1 ∉ S ∧ p.2 ∉ S) (pairEnergy V X)
  rw [Nat.cast_sub hm']
  linarith only [hL, hincident, hsum]
end Energy
end
end GeneralSoundnessKernel

