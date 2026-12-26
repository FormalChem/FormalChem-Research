module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity

@[expose] public section
set_option warningAsError false

open Matrix LJ8SoundnessKernel LJ8RigidityUniqueness
namespace Pure3DLJ8
noncomputable section

theorem rotate_dist (X : Points 8) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q * Qᵀ = 1)
    (i j : Fin 8) : sqDist (X * Q) i j = sqDist X i j := by
  have h : LJ8RigidityUniqueness.gram (X * Q) = LJ8RigidityUniqueness.gram X := by
    rw [LJ8RigidityUniqueness.gram,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X Q,
      hQ,Matrix.mul_one]
    rfl
  have e (A : Points 8) : sqDist A i j = LJ8RigidityUniqueness.gram A i i -
      2*LJ8RigidityUniqueness.gram A i j + LJ8RigidityUniqueness.gram A j j := by
    simp only [sqDist,LJ8RigidityUniqueness.gram,Matrix.mul_apply,transpose_apply,Fin.sum_univ_three]
    ring
  rw [e,e X,h]

theorem congruent_invariants {X Y : Config 8} (h : congruent X Y) :
    ljEnergy X = ljEnergy Y ∧ (CollisionFree X ↔ CollisionFree Y) := by
  obtain ⟨σ,b,Q,hQ,rfl⟩ := h
  have e (i j : Fin 8) :
      sqDist (LJ8RigidityUniqueness.translate b (LJ8RigidityUniqueness.relabel σ X) * Q) i j =
        sqDist X (σ i) (σ j) := by
    rw [rotate_dist _ _ hQ]
    simp [sqDist,LJ8RigidityUniqueness.translate,LJ8RigidityUniqueness.relabel]
  constructor
  · exact (Pure3DLJ6.energy_perm X σ).symm.trans
      (Finset.sum_congr rfl fun p _ => congrArg ljPair (e p.1 p.2).symm)
  · simp only [CollisionFree,e]
    exact ⟨fun hf i j ne => hf _ _ (σ.injective.ne ne), fun hf i j ne =>
      by simpa using hf (σ.symm i) (σ.symm j) (σ.symm.injective.ne ne)⟩

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem Certified.align {Y : Points 8} (hy : Certified Y) (X : Points 8)
    (hx : LJ8RigidityUniqueness.centered X) (hd : referenceError X V2.ref ≤ V2.cutoff) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Qᵀ = 1 ∧ rigidSlice Y (X*Q-Y) ∧
      frobNorm (X*Q-Y) ≤ 1/25 :=
  V2.align X Y V2.ref hx hy.centered hd hy.error hy.gram

theorem Certified.equal_after_rotation {Y : Points 8} (hy : Certified Y) (X : Points 8)
    (hx : LJ8RigidityUniqueness.centered X) (hd : referenceError X V2.ref ≤ V2.cutoff)
    (he : ljEnergy X ≤ ljEnergy Y) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Qᵀ = 1 ∧ X*Q = Y := by
  obtain ⟨Q,hQ,hs,hn⟩ := hy.align X hx hd
  refine ⟨Q,hQ,?_⟩
  by_contra hne
  have eq : ljEnergy (X*Q) = ljEnergy X := by simp only [ljEnergy,rotate_dist X Q hQ]
  exact (hy.strict _ hs hn hne).not_ge (eq.trans_le he)

theorem Certified.glue {Y : Points 8} (hy : Certified Y) (X : Config 8)
    (σ : Equiv.Perm (Fin 8)) (hd : referenceError (X ∘ σ) V2.ref ≤ V2.cutoff)
    (he : ljEnergy X ≤ ljEnergy Y) : congruent X Y := by
  obtain ⟨Q,hQ,eq⟩ := hy.equal_after_rotation _ (Rigidity.center_centered (X ∘ σ))
    (by rwa [Rigidity.center_error]) (by rwa [Rigidity.center_energy,Pure3DLJ6.energy_perm])
  exact ⟨σ,centerShift (X ∘ σ),Q,hQ,eq⟩

end
end Pure3DLJ8
