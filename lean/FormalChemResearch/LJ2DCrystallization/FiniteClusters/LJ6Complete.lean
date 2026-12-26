module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Orbits
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph3
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph7
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph35
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph36
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph37
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph39
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph44
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph45
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph60
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph102
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph103
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph106
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph107
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph110
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph120
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph121
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph616
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph617
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph656
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph657
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph659
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph684
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Graph692
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Unique
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Fan691
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Fan693
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.FiveEdges
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.SixEdges

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace MorseAnd2DLJ
noncomputable section

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_undoLabels (X Y : Config 2 6) (σ τ : Equiv.Perm (Fin 6))
    (h : congruent (X ∘ σ) (Y ∘ τ)) : congruent X Y := by
  obtain ⟨π,g,e⟩ := h
  refine ⟨(τ.symm.trans π).trans σ,g,?_⟩
  apply Matrix.ext
  intro i j
  have t := congrArg (fun A : Points 2 6 => A (τ.symm i) j) e
  change _ = Y (τ (τ.symm i)) j at t
  rw [τ.apply_symm_apply] at t
  exact t


set_option maxHeartbeats 3000000 in
/-- Among the 54 weak graph classes, deletion leaves 42, and the geometric
and polynomial exclusions leave just the nine-contact fan. -/
theorem lj6_minimizer_reduction (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X) :
    ∃ σ : Six.Perm, GlobalMinimizer (ljEnergy 2 6) (X ∘ σ) ∧ Six.mask (X ∘ σ) = 685 := by
  obtain ⟨σ,m,_,c⟩ := lj6_global_minimizer_census X h
  refine ⟨σ,m,?_⟩
  have split : ∀ n ∈ Six.survivors, n = 685 ∨
      n ∈ ([615,619,633,691,693,700,760,694,1880,922,921,5905,122,632,662,920,0,1,3,7,35,36,37,39,44,45,60,102,103,106,107,110,120,121,616,617,656,657,659,684,692] : List Nat) := by
    decide +kernel
  rcases split _ c with a|a
  · exact a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a
  · exact (Six.exclude615 _ m a).elim
  · exact (Six.exclude619 _ m a).elim
  · exact (Six.exclude633 _ m a).elim
  · exact (Six.exclude691 _ m a).elim
  · exact (Six.exclude693 _ m a).elim
  · exact (Six.exclude700 _ m a).elim
  · exact (Six.exclude760 _ m a).elim
  · exact (Six.exclude694 _ m a).elim
  · exact (Six.exclude1880 _ m a).elim
  · exact (Six.exclude922 _ m a).elim
  · exact (Six.exclude921 _ m a).elim
  · exact (Six.exclude5905 _ m a).elim
  · exact (Six.exclude122 _ m a).elim
  · exact (Six.exclude632 _ m a).elim
  · exact (Six.exclude662 _ m a).elim
  · exact (Six.exclude920 _ m a).elim
  · exact (Six.Replay.exclude0 _ m a).elim
  · exact (Six.Replay.exclude1 _ m a).elim
  · exact (Six.Replay.exclude3 _ m a).elim
  · exact (Six.Replay.exclude7 _ m a).elim
  · exact (Six.Replay.exclude35 _ m a).elim
  · exact (Six.Replay.exclude36 _ m a).elim
  · exact (Six.Replay.exclude37 _ m a).elim
  · exact (Six.Replay.exclude39 _ m a).elim
  · exact (Six.Replay.exclude44 _ m a).elim
  · exact (Six.Replay.exclude45 _ m a).elim
  · exact (Six.Replay.exclude60 _ m a).elim
  · exact (Six.Replay.exclude102 _ m a).elim
  · exact (Six.Replay.exclude103 _ m a).elim
  · exact (Six.Replay.exclude106 _ m a).elim
  · exact (Six.Replay.exclude107 _ m a).elim
  · exact (Six.Replay.exclude110 _ m a).elim
  · exact (Six.Replay.exclude120 _ m a).elim
  · exact (Six.Replay.exclude121 _ m a).elim
  · exact (Six.Replay.exclude616 _ m a).elim
  · exact (Six.Replay.exclude617 _ m a).elim
  · exact (Six.Replay.exclude656 _ m a).elim
  · exact (Six.Replay.exclude657 _ m a).elim
  · exact (Six.Replay.exclude659 _ m a).elim
  · exact (Six.Replay.exclude684 _ m a).elim
  · exact (Six.Replay.exclude692 _ m a).elim


theorem lj6_subcluster_lower (Y : Config 2 6) (hf : CollisionFree Y) :
    -187165487/20000000 ≤ ljEnergy 2 6 Y := by
  obtain ⟨X,h,_⟩ := lj6_global_minimizer_exists
  obtain ⟨σ,m,t⟩ := lj6_minimizer_reduction X h
  exact (lj6_candidate_localization _ m t).1.trans (m.2 Y hf)

/-- An aligned minimizing representative lies within 1/20000 of the rational fan. -/
theorem lj6_global_minimizer_shape (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X) :
    ∃ Z : Points 2 6, congruent X Z ∧ GlobalMinimizer (ljEnergy 2 6) Z ∧ Six.mask Z = 685 ∧
      rigidSlice Six.reference (Z-Six.reference) ∧ frobSq (Z-Six.reference) ≤ (1/20000)^2 := by
  obtain ⟨σ,m,t⟩ := lj6_minimizer_reduction X h
  obtain ⟨_,Z,c,e⟩ := lj6_candidate_localization _ m t
  exact ⟨Z,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_undoLabels X Z σ (Equiv.refl _) c,e⟩

theorem lj6_uniqueness_reduction
    (candidate : ∀ X Y : Config 2 6, GlobalMinimizer (ljEnergy 2 6) X →
      GlobalMinimizer (ljEnergy 2 6) Y → Six.mask X = 685 → Six.mask Y = 685 → congruent X Y)
    (X Y : Config 2 6) (hx : GlobalMinimizer (ljEnergy 2 6) X)
    (hy : GlobalMinimizer (ljEnergy 2 6) Y) : congruent X Y := by
  obtain ⟨σ,m,t⟩ := lj6_minimizer_reduction X hx
  obtain ⟨τ,n,u⟩ := lj6_minimizer_reduction Y hy
  exact _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_undoLabels X Y σ τ (candidate _ _ m n t u)

/-- Any two global minimizers agree up to relabeling and a Euclidean isometry. -/
theorem lj6_global_minimizer_unique (X Y : Config 2 6)
    (hx : GlobalMinimizer (ljEnergy 2 6) X) (hy : GlobalMinimizer (ljEnergy 2 6) Y) :
    congruent X Y :=
  lj6_uniqueness_reduction lj6_candidate_unique X Y hx hy

end
end MorseAnd2DLJ
