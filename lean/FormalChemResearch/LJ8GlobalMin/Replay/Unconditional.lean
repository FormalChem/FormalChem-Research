module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Assembly
public import FormalChemResearch.LJ8GlobalMin.Replay.AllNonCandidate

@[expose] public section

open LJ8SoundnessKernel Pure3DLJ8
open GeneralRigidityUniqueness (GlobalMinimizer)

namespace Unconditional

set_option maxRecDepth 32768 in
theorem lj8_global_optimality_and_uniqueness_unconditional :
    ∃ Y : Config 8, CollisionFree Y ∧
      GlobalMinimizer (LJ2DSeparationAndWitness.ljEnergy 3 8) Y ∧
      (∀ X : Config 8, GlobalMinimizer (LJ2DSeparationAndWitness.ljEnergy 3 8) X ↔
        LJ8RigidityUniqueness.congruent X Y) ∧
      exactEnergyLower ≤ ljEnergy Y ∧ ljEnergy Y ≤ exactEnergyUpper := by
  have hList : AllNonCandidate.nonCandidateMasks = Pure3DLJ8.nonCandidateMasks := rfl
  refine Pure3DLJ8.lj8_global_optimality_and_uniqueness_of_non_candidate ?_
  refine Pure3DLJ8.nonCandidate_of_hasMask ?_
  intro m hm X hf hs he
  exact AllNonCandidate.excluded_of_hasMask m (hList.symm ▸ hm) X hf hs he

end Unconditional
