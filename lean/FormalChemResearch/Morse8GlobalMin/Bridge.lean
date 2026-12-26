module

public import FormalChemResearch.Morse8GlobalMin.Potential
public import FormalChemResearch.Morse8GlobalMin.Forces
public import FormalChemResearch.Morse8GlobalMin.Procrustes
public import FormalChemResearch.Morse8GlobalMin.Full.KernelSoundness
public import FormalChemResearch.Morse8GlobalMin.Full.KernelSoundness2
public import FormalChemResearch.Morse8GlobalMin.Full.KernelRigidity
public import FormalChemResearch.Morse8GlobalMin.Full.KernelRigidity2
public import FormalChemResearch.Morse8GlobalMin.Full.KernelMorse

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common

/-- Stage 1's fixed `rho = 3` Morse potential agrees with the Full kernel API. -/
theorem morseU_eq_full (r : ℝ) :
    morseU r = MorseSeparationAndTransition.morseU 3 r := by
  simp [morseU, MorseSeparationAndTransition.morseU, rho]

theorem morsePair_eq_full (r : ℝ) :
    morsePair r = MorseSeparationAndTransition.morsePair 3 r := by
  simp [morsePair, MorseSeparationAndTransition.morsePair, morseU_eq_full]

/-- Stage 1's energy is the Full kernel energy at `rho = 3`, `d = 3`, `N = 8`. -/
theorem energy_eq_full (X : Config) :
    energy X = MorseSeparationAndTransition.morseEnergy 3 3 8 X := by
  rw [energy_eq_sum]
  unfold MorseSeparationAndTransition.morseEnergy GeneralSoundnessKernel.energy
  simp only [GeneralSoundnessKernel.pairEnergy, GeneralSoundnessKernel.unorderedPairs,
    morseDistance, GeneralSoundnessKernel.sqDist, sqDist_eq_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp [morsePair_eq_full]

/-- Stage 1's collision-freeness agrees with the Full kernel predicate. -/
theorem collisionFree_iff_full (X : Config) :
    CollisionFree X ↔ GeneralSoundnessKernel.CollisionFree X := by
  unfold CollisionFree GeneralSoundnessKernel.CollisionFree
  apply forall_congr'; intro i
  apply forall_congr'; intro j
  apply imp_congr_right; intro _
  rw [sqDist_eq_sum]
  unfold GeneralSoundnessKernel.sqDist
  rfl

/-- Stage 1's global-minimizer predicate agrees with the Full kernel predicate. -/
theorem globalMinimizer_iff_full (X : Config) :
    GlobalMinimizer (energyN (n := 8)) X ↔
      GeneralRigidityUniqueness.GlobalMinimizer
        (MorseSeparationAndTransition.morseEnergy 3 3 8) X := by
  unfold GlobalMinimizer GeneralRigidityUniqueness.GlobalMinimizer
  rw [collisionFree_iff_full]
  have hE : ∀ Z : Config, energyN (n := 8) Z = MorseSeparationAndTransition.morseEnergy 3 3 8 Z := by
    intro Z
    exact energy_eq_full Z
  constructor
  · intro h
    exact ⟨h.1, fun Z hZ => by
      rw [← hE Z, ← hE X]
      exact h.2 Z ((collisionFree_iff_full Z).mpr hZ)⟩
  · intro h
    exact ⟨h.1, fun Z hZ => by
      rw [hE Z, hE X]
      exact h.2 Z ((collisionFree_iff_full Z).mp hZ)⟩

/-- Stage 1's rigid-permutation congruence agrees with the Full kernel relation. -/
theorem congruent_iff_full (X Y : Config) :
    congruent X Y ↔ GeneralRigidityUniqueness.congruent X Y := by
  unfold congruent GeneralRigidityUniqueness.congruent
  constructor
  · rintro ⟨σ, g, h⟩
    refine ⟨σ, ⟨g.orthogonal, g.translation⟩, ?_⟩
    exact h
  · rintro ⟨σ, g, h⟩
    refine ⟨σ, ⟨g.orthogonal, g.translation⟩, ?_⟩
    exact h

end FormalChemResearch.Morse8GlobalMin
