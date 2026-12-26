module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Ordered

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness
namespace MorseAnd2DLJ

/-- Any two global minimizers of the five-particle planar Lennard-Jones
energy agree up to relabeling and a Euclidean isometry. -/
theorem lj5_global_minimizer_unique (X Y : Config 2 5)
    (hx : GlobalMinimizer (ljEnergy 2 5) X)
    (hy : GlobalMinimizer (ljEnergy 2 5) Y) :
    congruent X Y := by
  rcases lj5_uniqueness_reduction with unique | ⟨Z,hz,hm⟩
  · exact unique X Y hx hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h
  · exact (Five.Replay.exclude0 Z hz h).elim
  · exact (Five.Replay.exclude1 Z hz h).elim
  · exact (Five.Replay.exclude3 Z hz h).elim

end MorseAnd2DLJ
