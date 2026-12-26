module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.TreeReplay
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Deletion

@[expose] public section
set_option warningAsError false

/-! The v2 census, the coordinates of the candidate, and the earlier
rigidity assembly use three distinct labellings of the same weak graph. -/

open LJ8SoundnessKernel Finset
namespace Pure3DLJ8
noncomputable section

def censusLabels : Equiv.Perm (Fin 8) where
  toFun := ![7,6,4,5,2,3,1,0]
  invFun := ![7,6,4,5,2,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def candidateLabels : Equiv.Perm (Fin 8) where
  toFun := ![5,6,0,1,4,2,3,7]
  invFun := ![2,3,5,6,4,0,1,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

open LJ8RigidityUniqueness (weakEdges csWeakEdges)

theorem transport {X : Config 8} {m : ℕ} (h : HasMask X m)
    (σ : Equiv.Perm (Fin 8))
    (hc : ∀ i j : Fin 8, (i,j) ∈ csWeakEdges ↔
      i < j ∧ m.testBit (edgeIndex (σ i) (σ j)) = true) :
    weakEdges (LJ8RigidityUniqueness.relabel σ X) = csWeakEdges := by
  classical
  ext ⟨i,j⟩
  rw [hc]
  simp only [weakEdges,unorderedPairs,mem_filter,mem_univ,true_and]
  change i < j ∧ Weak X (σ i) (σ j) ↔ _
  by_cases hij : i < j
  · rw [h _ _ (σ.injective.ne hij.ne)]
  simp [hij]

theorem census_mask_to_cs {X : Config 8} (h : HasMask X 304679) :
    weakEdges (LJ8RigidityUniqueness.relabel censusLabels X) = csWeakEdges :=
  transport h censusLabels (by decide +kernel)

theorem candidate_mask_to_cs {X : Config 8} (h : HasMask X 153240326) :
    weakEdges (LJ8RigidityUniqueness.relabel candidateLabels X) = csWeakEdges :=
  transport h candidateLabels (by decide +kernel)

end
end Pure3DLJ8
