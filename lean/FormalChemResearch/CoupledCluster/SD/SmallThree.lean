module

public import FormalChemResearch.CoupledCluster.SD.ThreeHoles

@[expose] public section


noncomputable section
open Module

namespace FormalChemResearch.CCSD

variable (K : Type) [Field K] [CharZero K]

def stratumBound3 (v r : ℕ) :=
  r*v + (3-r)*r + (Nat.choose (v-r) 3 + 3 * Nat.choose v 2 - Nat.choose v 3)

theorem ranks34 : List.map (stratumBound3 4) (List.range 4) = [18,21,24,26] := by decide
theorem ranks35 : List.map (stratumBound3 5) (List.range 4) = [30,31,33,35] := by decide

theorem ccsd_three_upper (v n : ℕ) (h : ∀ r ≤ 3, stratumBound3 v r ≤ n) :
    krullDim (ccsdZeroLocus K 3 v) ≤ n := by
  apply krull_upper_of_generic
  intro F _ _ x hx hp
  let s := x ∘ Sum.inl
  let r := (singleMatrix s).rank
  have hr : r ≤ 3 := by
    simpa [Occ, Fintype.card_finset_len] using (singleMatrix s).rank_le_card_height
  obtain ⟨hS,hY,_⟩ := trdeg_ccsd hx hp
  rw [← trdeg_add_eq K (IntermediateField.adjoin K (Set.range s))]
  refine (add_le_add hS hY).trans ?_
  rw [← Nat.cast_add]
  have hn := h r hr
  unfold stratumBound3 at hn
  have hk := kernel_three_bound s
  have hh : r * v + (3-r)*r + finrank F (multiplySingle s).ker ≤ n := by
    change _ + _ ≤ (v - r).choose 3 + _ at hk
    omega
  exact_mod_cast hh

variable [IsAlgClosed K]

theorem ccsd_34_dimension : krullDim (ccsdZeroLocus K 3 4) = 26 := by
  have h := ccsd_krull_lower K 3 4
  rw [show ccsdEqs 3 4 = 4 by decide, show ccsdVars 3 4 = 30 by decide] at h
  exact le_antisymm (ccsd_three_upper K 4 26 (by intro r hr; interval_cases r <;> decide)) (by omega)

theorem ccsd_35_dimension : krullDim (ccsdZeroLocus K 3 5) = 35 := by
  have h := ccsd_krull_lower K 3 5
  rw [show ccsdEqs 3 5 = 10 by decide, show ccsdVars 3 5 = 45 by decide] at h
  exact le_antisymm (ccsd_three_upper K 5 35 (by intro r hr; interval_cases r <;> decide)) (by omega)

theorem ccsd_34_complete_intersection : IsCompleteIntersection (ccsdZeroLocus K 3 4) := by
  rw [IsCompleteIntersection, ccsd_34_dimension]; decide

theorem ccsd_35_complete_intersection : IsCompleteIntersection (ccsdZeroLocus K 3 5) := by
  rw [IsCompleteIntersection, ccsd_35_dimension]; decide

end FormalChemResearch.CCSD
