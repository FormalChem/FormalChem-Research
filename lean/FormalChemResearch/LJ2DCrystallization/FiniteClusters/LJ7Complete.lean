module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Slice
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Orbits
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Census
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Exclusions
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Unique

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace MorseAnd2DLJ
noncomputable section

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_undoLabels (X Y : Config 2 7) (σ τ : Equiv.Perm (Fin 7))
    (h : congruent (X ∘ σ) (Y ∘ τ)) : congruent X Y := by
  obtain ⟨π,g,e⟩ := h
  refine ⟨(τ.symm.trans π).trans σ,g,?_⟩
  apply Matrix.ext
  intro i j
  have t := congrArg (fun A : Points 2 7 => A (τ.symm i) j) e
  change _ = Y (τ (τ.symm i)) j at t
  rw [τ.apply_symm_apply] at t
  exact t


/-- Of the 374 possible weak graphs, subcluster bounds leave 143.
The interval and moment certificates rule out 142 of these. -/
theorem lj7_minimizer_reduction (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ∃ σ : Seven.Perm, GlobalMinimizer (ljEnergy 2 7) (X ∘ σ) ∧ Seven.mask (X ∘ σ) = 43868 := by
  obtain ⟨σ,m,_,p⟩ := lj7_global_minimizer_census X h
  exact ⟨σ,m,Seven.Replay.eliminate _ m p⟩

/-- The Euclidean motion may reverse orientation. Its scale is fixed. -/
theorem lj7_global_minimizer_shape (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    congruent X Seven.reference := by
  obtain ⟨σ,m,p⟩ := lj7_minimizer_reduction X h
  exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_undoLabels X Seven.reference σ (Equiv.refl _) (lj7_candidate_shape _ m p)

/-- The regular hexagon with its central particle attains the global minimum. -/
theorem lj7_hexagon_global_minimizer : GlobalMinimizer (ljEnergy 2 7) Seven.hexagon := by
  obtain ⟨X,h,_⟩ := lj7_global_minimizer_exists
  exact (congruent_globalMinimizer Seven.invariant7 (lj7_global_minimizer_shape X h)).mp h

theorem lj7_hexagon_energy : ljEnergy 2 7 Seven.hexagon = -149827467/11952857 := by
  rw [Seven.hexagon_energy]
  have e := Seven.at_multiple 1
  rw [one_mul] at e
  rw [← e,← Seven.at_multiple 3,← Seven.at_multiple 4]
  norm_num [Seven.potential]

theorem lj7_energy_lower_bound (X : Config 2 7) (hf : CollisionFree X) :
    -149827467/11952857 ≤ ljEnergy 2 7 X :=
  lj7_hexagon_energy.symm.trans_le (lj7_hexagon_global_minimizer.2 X hf)

theorem lj7_uniqueness_reduction
    (candidate : ∀ X Y : Config 2 7, GlobalMinimizer (ljEnergy 2 7) X →
      GlobalMinimizer (ljEnergy 2 7) Y → Seven.mask X = 43868 → Seven.mask Y = 43868 → congruent X Y)
    (X Y : Config 2 7) (hx : GlobalMinimizer (ljEnergy 2 7) X)
    (hy : GlobalMinimizer (ljEnergy 2 7) Y) : congruent X Y := by
  obtain ⟨σ,m,t⟩ := lj7_minimizer_reduction X hx
  obtain ⟨τ,n,u⟩ := lj7_minimizer_reduction Y hy
  exact _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_undoLabels X Y σ τ (candidate _ _ m n t u)

/-- Any two global minimizers agree up to relabeling and a Euclidean isometry. -/
theorem lj7_global_minimizer_unique (X Y : Config 2 7)
    (hx : GlobalMinimizer (ljEnergy 2 7) X) (hy : GlobalMinimizer (ljEnergy 2 7) Y) :
    congruent X Y :=
  lj7_uniqueness_reduction lj7_candidate_unique X Y hx hy

end
end MorseAnd2DLJ
