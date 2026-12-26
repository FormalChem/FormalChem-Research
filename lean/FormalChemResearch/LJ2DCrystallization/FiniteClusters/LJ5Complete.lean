module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Alignment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace MorseAnd2DLJ
noncomputable section

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_undoLabels (X Y : Config 2 5) (σ τ : Equiv.Perm (Fin 5))
    (h : congruent (X ∘ σ) (Y ∘ τ)) : congruent X Y := by
  obtain ⟨π,g,e⟩ := h
  refine ⟨(τ.symm.trans π).trans σ,g,?_⟩
  apply Matrix.ext
  intro i j
  have t := congrArg (fun A : Points 2 5 => A (τ.symm i) j) e
  change _ = Y (τ (τ.symm i)) j at t
  rw [τ.apply_symm_apply] at t
  exact t

/-- Any failure of global uniqueness would have a minimizing witness in
one of the three remaining weak graph classes. -/
theorem lj5_uniqueness_reduction :
    (∀ X Y : Config 2 5, GlobalMinimizer (ljEnergy 2 5) X →
      GlobalMinimizer (ljEnergy 2 5) Y → congruent X Y) ∨
    ∃ X : Config 2 5, GlobalMinimizer (ljEnergy 2 5) X ∧
      Five.mask X ∈ ([0,1,3] : List Nat) := by
  classical
  apply or_iff_not_imp_right.mpr
  intro ex
  have labeled (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X) :
      ∃ σ : Equiv.Perm (Fin 5), GlobalMinimizer (ljEnergy 2 5) (X ∘ σ) ∧
        Five.mask (X ∘ σ) = 21 := by
    obtain ⟨σ,m,t⟩ := lj5_global_minimizer_census X h
    have bad : Five.mask (X ∘ σ) ∉ ([0,1,3] : List Nat) := fun u => ex ⟨_,m,u⟩
    refine ⟨σ,m,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t bad
    tauto
  intro X Y hx hy
  obtain ⟨σ,m,t⟩ := labeled X hx
  obtain ⟨τ,n,u⟩ := labeled Y hy
  exact _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_undoLabels X Y σ τ (lj5_candidate_unique _ _ m n t u)

end
end MorseAnd2DLJ
