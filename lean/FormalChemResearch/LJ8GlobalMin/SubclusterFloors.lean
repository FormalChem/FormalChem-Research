module

public import FormalChemResearch.LJ8GlobalMin.Assembly
public import FormalChemResearch.LJ8GlobalMin.Unconditional.UnconditionalSubclusters

/-!
# Bridges to the migrated unconditional subcluster floors

The migrated v3.2 layer proves the unconditional three-dimensional subcluster
lower bounds `L6 ≥ -3267/257` and `L7 ≥ -165053841681/10¹⁰` in the legacy
`LJ8SoundnessKernel` model.  This module transports them to the v4
`FormalChemResearch.Common` configuration and energy definitions.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-- Squared distance in the legacy soundness kernel agrees with the v4 one. -/
theorem legacy_sqDist_eq {N : ℕ} (X : Config 3 N) (i j : Fin N) :
    LJ8SoundnessKernel.sqDist X i j = sqDist X i j := by
  simp only [LJ8SoundnessKernel.sqDist, sqDist, dotProduct, Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Collision-freeness in the legacy soundness kernel agrees with the v4 one. -/
theorem legacy_collisionFree_iff {N : ℕ} (X : Config 3 N) :
    LJ8SoundnessKernel.CollisionFree X ↔ CollisionFree X := by
  unfold LJ8SoundnessKernel.CollisionFree CollisionFree
  constructor
  · intro h i j hij
    rw [← legacy_sqDist_eq X i j]
    exact h i j hij
  · intro h i j hij
    rw [legacy_sqDist_eq X i j]
    exact h i j hij

/-- The legacy pair potential agrees with the v4 one. -/
theorem legacy_ljPair_eq (q : ℝ) : LJ8SoundnessKernel.ljPair q = ljPair q :=
  (ljPair_eq q).symm

/-- The legacy LJ8 energy agrees with the v4 energy. -/
theorem legacy_ljEnergy_eq_energy {N : ℕ} (X : Config 3 N) :
    LJ8SoundnessKernel.ljEnergy X = energy N X := by
  unfold LJ8SoundnessKernel.ljEnergy
  rw [energy_eq_sum_unordered]
  apply Finset.sum_congr rfl
  intro p _
  rw [legacy_sqDist_eq, legacy_ljPair_eq]

/-- Squared distance in the general soundness kernel agrees with the v4 one. -/
theorem gen_sqDist_eq {N : ℕ} (X : Config 3 N) (i j : Fin N) :
    GeneralSoundnessKernel.sqDist X i j = sqDist X i j := by
  simp only [GeneralSoundnessKernel.sqDist, sqDist, dotProduct, Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Collision-freeness in the general soundness kernel agrees with the v4 one. -/
theorem gen_collisionFree_iff {N : ℕ} (X : Config 3 N) :
    GeneralSoundnessKernel.CollisionFree X ↔ CollisionFree X := by
  unfold GeneralSoundnessKernel.CollisionFree CollisionFree
  constructor
  · intro h i j hij
    rw [← gen_sqDist_eq X i j]
    exact h i j hij
  · intro h i j hij
    rw [gen_sqDist_eq X i j]
    exact h i j hij

/-- The planar-separation module's LJ energy agrees with the v4 energy. -/
theorem gen_ljEnergy_eq_energy {N : ℕ} (X : Config 3 N) :
    LJ2DSeparationAndWitness.ljEnergy 3 N X = energy N X := by
  unfold LJ2DSeparationAndWitness.ljEnergy
  rw [energy_eq_sum_unordered]
  apply Finset.sum_congr rfl
  intro p _
  rw [gen_sqDist_eq]
  unfold LJ2DSeparationAndWitness.ljPair
  exact (ljPair_eq _).symm

/-- The legacy global-minimiser predicate agrees with the v4 one. -/
theorem legacy_globalMinimizer_iff {N : ℕ} (X : Config 3 N) :
    GeneralRigidityUniqueness.GlobalMinimizer (LJ2DSeparationAndWitness.ljEnergy 3 N) X ↔
      GlobalMinimizer N X := by
  unfold GeneralRigidityUniqueness.GlobalMinimizer GlobalMinimizer
  rw [gen_collisionFree_iff X]
  constructor
  · rintro ⟨hf, hmin⟩
    refine ⟨hf, fun Z hZ => ?_⟩
    have h := hmin Z ((gen_collisionFree_iff Z).mpr hZ)
    rwa [gen_ljEnergy_eq_energy, gen_ljEnergy_eq_energy] at h
  · rintro ⟨hf, hmin⟩
    refine ⟨hf, fun Z hZ => ?_⟩
    have h := hmin Z ((gen_collisionFree_iff Z).mp hZ)
    rwa [gen_ljEnergy_eq_energy, gen_ljEnergy_eq_energy]

/-- Unconditional `L6` floor in the v4 model: `E₆ ≥ -3267/257`. -/
theorem lj6_energy_lower_bound (X : Config 3 6) (hx : CollisionFree X) :
    -(3267 : ℝ) / 257 ≤ energy 6 X := by
  have h := UnconditionalSubclusters.lj3d_n6_energy_lower_bound X
    ((legacy_collisionFree_iff X).mpr hx)
  rwa [legacy_ljEnergy_eq_energy] at h

/-- Unconditional `L7` floor in the v4 model: `E₇ ≥ -165053841681/10¹⁰`. -/
theorem lj7_energy_lower_bound (X : Config 3 7) (hx : CollisionFree X) :
    -(165053841681 : ℝ) / 10 ^ 10 ≤ energy 7 X := by
  have h := UnconditionalSubclusters.lj3d_n7_energy_lower_bound X
    ((legacy_collisionFree_iff X).mpr hx)
  rw [legacy_ljEnergy_eq_energy] at h
  have h' : -(165053841681 : ℝ) / 10 ^ 10 = -(165053841681 : ℝ) / 10000000000 := by norm_num
  rwa [h']

/-- Unconditional `L5` floor in the v4 model: `E₅ ≥ -71123847/7812500`. -/
theorem lj5_energy_lower_bound (X : Config 3 5) (hx : CollisionFree X) :
    -(71123847 : ℝ) / 7812500 ≤ energy 5 X := by
  have h := UnconditionalSubclusters.lj3d_n5_energy_lower_bound X
    ((legacy_collisionFree_iff X).mpr hx)
  rwa [legacy_ljEnergy_eq_energy] at h

end FormalChemResearch.LJ8GlobalMin
