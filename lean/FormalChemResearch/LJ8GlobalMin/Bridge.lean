module

public import FormalChemResearch.LJ8GlobalMin.SubclusterFloors
public import FormalChemResearch.LJ8GlobalMin.LJ9
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Assembly
public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ9.Main

/-!
# Bridge between the migrated v3.2 layer and the v4 statements

The migrated `Unconditional.*` modules preserve the v3.2 namespaces and prove
the legacy unconditional 3D LJ8 theorem, together with the legacy LJ9 layer
whose main theorem is conditional on an explicit `Replay` interface (the
migrated `Unconditional/LJ9/` modules retain the full
`SlicedHessianCertificate`).  This module only transports the legacy
unconditional LJ8 statement to the v4 `FormalChemResearch.Common` model; it
does not assert an unconditional LJ9 theorem.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Matrix
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-- The transpose of an orthogonal matrix is orthogonal. -/
theorem transpose_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ) : Qᵀ ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff']
  rw [mem_orthogonalGroup_iff] at hQ
  simpa using hQ

/-- The legacy `LJ8RigidityUniqueness.congruent` relation agrees with v4 congruence. -/
theorem legacy_congruent_iff {N : ℕ} {X Y : Config 3 N} :
    LJ8RigidityUniqueness.congruent X Y ↔ congruent X Y := by
  constructor
  · rintro ⟨σ, b, Q, hQ, hY⟩
    refine ⟨Qᵀ, ?_, fun k => ∑ l, b l * Q l k, σ, ?_⟩
    · rw [mem_orthogonalGroup_iff]
      rw [transpose_transpose]
      have hmem : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
        rw [mem_orthogonalGroup_iff]
        exact hQ
      rw [mem_orthogonalGroup_iff'] at hmem
      exact hmem
    · rw [← hY]
      funext i k
      simp only [rigid, permute, LJ8RigidityUniqueness.translate,
        LJ8RigidityUniqueness.relabel, Matrix.mul_apply, Matrix.mulVec_apply_eq_sum,
        Matrix.of_apply, transpose_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Function.comp_apply]
      have h1 : (∑ j : Fin 3, X (σ i) j * Q j k) =
          ∑ j : Fin 3, Q j k * X (σ i) j := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [h1]
  · rintro ⟨Q, hQ, a, σ, hY⟩
    refine ⟨σ, Qᵀ *ᵥ a, Qᵀ, ?_, ?_⟩
    · rw [transpose_transpose]
      have hmem := hQ
      rw [mem_orthogonalGroup_iff'] at hmem
      exact hmem
    · rw [hY]
      funext i k
      simp only [rigid, permute, LJ8RigidityUniqueness.translate,
        LJ8RigidityUniqueness.relabel, Matrix.mul_apply, Matrix.mulVec_apply_eq_sum,
        Matrix.of_apply, transpose_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Function.comp_apply]
      have h1 : (∑ j : Fin 3, X (σ i) j * Q k j) =
          ∑ j : Fin 3, Q k j * X (σ i) j := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      have h2 : (∑ l : Fin 3, (∑ m : Fin 3, Q m l * a m) * Q k l) = a k := by
        calc (∑ l : Fin 3, (∑ m : Fin 3, Q m l * a m) * Q k l)
            = ∑ m : Fin 3, a m * (∑ l : Fin 3, Q k l * Q m l) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro m _
                apply Finset.sum_congr rfl
                intro l _
                ring
          _ = ∑ m : Fin 3, a m * (Q * Qᵀ) k m := by
                apply Finset.sum_congr rfl
                intro m _
                simp [Matrix.mul_apply, Matrix.transpose_apply]
          _ = ∑ m : Fin 3, a m * (1 : Matrix (Fin 3) (Fin 3) ℝ) k m := by
                have hmem := hQ
                rw [mem_orthogonalGroup_iff] at hmem
                rw [hmem]
          _ = a k := by
                rw [Finset.sum_eq_single k]
                · simp
                · intro m _ hmk
                  rw [Matrix.one_apply_ne (Ne.symm hmk)]
                  simp
                · intro hk
                  exact absurd (Finset.mem_univ k) hk
      rw [h1, h2]

/-- Transport lemma: the legacy unconditional LJ8 theorem (as a conclusion
hypothesis `h`) transported to the v4 model.  This is not itself an
unconditional theorem; the unconditional v4 entry is obtained by applying this
lemma to the replay-proved legacy theorem in `Replay/Unconditional.lean.in`. -/
theorem lj8_global_optimality_and_uniqueness_of_legacy
    (h : ∃ Y : Config 3 8, LJ8SoundnessKernel.CollisionFree Y ∧
      GeneralRigidityUniqueness.GlobalMinimizer (LJ2DSeparationAndWitness.ljEnergy 3 8) Y ∧
      (∀ X : Config 3 8,
        GeneralRigidityUniqueness.GlobalMinimizer (LJ2DSeparationAndWitness.ljEnergy 3 8) X ↔
          LJ8RigidityUniqueness.congruent X Y) ∧
      exactEnergyLower ≤ LJ8SoundnessKernel.ljEnergy Y ∧
      LJ8SoundnessKernel.ljEnergy Y ≤ exactEnergyUpper) :
    ∃ Y : Config 3 8, CollisionFree Y ∧ GlobalMinimizer 8 Y ∧
      (∀ X : Config 3 8, GlobalMinimizer 8 X ↔ congruent X Y) ∧
      exactEnergyLower ≤ energy 8 Y ∧ energy 8 Y ≤ exactEnergyUpper := by
  obtain ⟨Y, hf, hmin, huniq, hlo, hhi⟩ := h
  refine ⟨Y, (legacy_collisionFree_iff Y).mp hf, (legacy_globalMinimizer_iff Y).mp hmin, ?_,
    ?_, ?_⟩
  · intro X
    rw [← legacy_globalMinimizer_iff X, ← legacy_congruent_iff (X := X) (Y := Y)]
    exact huniq X
  · rwa [legacy_ljEnergy_eq_energy] at hlo
  · rwa [legacy_ljEnergy_eq_energy] at hhi

/-- The v4 LJ8 theorem from the migrated unconditional assembly plus the
non-candidate exclusion hypothesis (the replay step supplies the latter). -/
theorem lj8_global_optimality_and_uniqueness_v4_of_nonCandidate
    (hNonCand : ∀ m ∈ Pure3DLJ8.nonCandidateMasks, ∀ X : Config 3 8,
      LJ8SoundnessKernel.CollisionFree X → Pure3DLJ8.Stationary X →
      LJ8SoundnessKernel.ljEnergy X ≤ Pure3DLJ8.U8 → Pure3DLJ8.HasMask X m → False) :
    ∃ Y : Config 3 8, CollisionFree Y ∧ GlobalMinimizer 8 Y ∧
      (∀ X : Config 3 8, GlobalMinimizer 8 X ↔ congruent X Y) ∧
      exactEnergyLower ≤ energy 8 Y ∧ energy 8 Y ≤ exactEnergyUpper :=
  lj8_global_optimality_and_uniqueness_of_legacy
    (Pure3DLJ8.lj8_global_optimality_and_uniqueness_of_non_candidate
      (Pure3DLJ8.nonCandidate_of_hasMask hNonCand))

end FormalChemResearch.LJ8GlobalMin
