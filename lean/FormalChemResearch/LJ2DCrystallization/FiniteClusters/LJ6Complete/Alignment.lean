module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Candidate

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Matrix
abbrev reference : Points 2 6 := fan
theorem invariant6 : SymmetryInvariant (ljEnergy 2 6) := by
  rintro X _ ⟨σ,g,rfl⟩
  unfold ljEnergy
  simp_rw [sameDistance]
  exact (Six.invariant X σ ljPair (by norm_num [ljPair])).symm

theorem conditioning : gramLower (18/10) ((GeneralRigidityUniqueness.center reference)ᵀ * GeneralRigidityUniqueness.center reference) := by
  intro v
  norm_num [Function.swap,quadratic,dotProduct,mulVec,Matrix.mul_apply,transpose_apply,
    GeneralRigidityUniqueness.center,GeneralRigidityUniqueness.translate,centerShift,reference,fan,Fin.sum_univ_succ]
  linarith only [sq_nonneg (v 0),sq_nonneg (v 1)]

theorem common6 {X Y Z : Points 2 6} (hx : congruent X Z) (hy : congruent Y Z) :
    congruent X Y := by
  obtain ⟨σ,g,hg⟩ := hx
  obtain ⟨τ,h,hh⟩ := hy
  let Q : OrthogonalMatrix 2 := g.orthogonal
  let R : OrthogonalMatrix 2 := h.orthogonal
  have hr : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp h.orthogonal.property
  have ht : Rᵀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff' _ _).mpr
    rwa [transpose_transpose]
  let m : RigidMotion 2 := ⟨⟨Q*Rᵀ, (Matrix.orthogonalGroup _ _).mul_mem g.orthogonal.property ht⟩,
    (g.translation-h.translation) ᵥ* Rᵀ⟩
  refine ⟨τ.symm.trans σ,m,?_⟩
  apply Matrix.ext
  intro i j
  have t : X (σ (τ.symm i)) ᵥ* Q + g.translation =
      Y (τ (τ.symm i)) ᵥ* R + h.translation :=
    congrArg (fun A : Points 2 6 => A (τ.symm i)) (hg.trans hh.symm)
  rw [τ.apply_symm_apply] at t
  suffices e : X (σ (τ.symm i)) ᵥ* (Q * Rᵀ) + (g.translation-h.translation) ᵥ* Rᵀ = Y i from
    congrFun e j
  rw [← vecMul_vecMul, ← add_vecMul, ← add_sub_assoc, t, add_sub_cancel_right,
    vecMul_vecMul, hr, vecMul_one]

theorem spanEdge (X : Points 2 6) (i j : Fin 6) (hne : i ≠ j) :
    sqDist X i j ≤ 2*frobSq X := by
  let r := fun k => ∑ l, X k l ^ 2
  have le : ∑ k ∈ ({i,j} : Finset (Fin 6)), r k ≤ frobSq X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp [r,hne,Fin.sum_univ_two] at le
  simp only [sqDist,Fin.sum_univ_two]
  linarith only [le,sq_nonneg (X i 0+X j 0),sq_nonneg (X i 1+X j 1)]


end
end MorseAnd2DLJ.Six
