module

public import FormalChemResearch.Common.PairPotential

@[expose] public section
noncomputable section
namespace FormalChemResearch.Common
open Matrix
open Chemlib.ComputationalChemistry

variable {d N : ℕ} (V : ℝ → ℝ) (X : Config d N)
  (Q : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ) (σ : Equiv.Perm (Fin N))

def rigid : Config d N := fun i => Q *ᵥ X i + a

def permute : Config d N := X ∘ σ

theorem sqDist_rigid (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (i j : Fin N) :
    sqDist (rigid X Q a) i j = sqDist X i j := by
  have h : Qᵀ * Q = 1 := by rwa [← mem_orthogonalGroup_iff']
  simp only [sqDist, rigid, add_sub_add_right_eq_sub, ← mulVec_sub]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

theorem collisionFree_rigid (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) :
    CollisionFree (rigid X Q a) ↔ CollisionFree X := by
  simp only [CollisionFree, sqDist_rigid X Q a hQ]

theorem pairSum_rigid (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) :
    pairSum V (rigid X Q a) = pairSum V X := by
  simp only [pairSum, sqDist_rigid X Q a hQ]

theorem sqDist_permute (i j : Fin N) :
    sqDist (permute X σ) i j = sqDist X (σ i) (σ j) := rfl

theorem collisionFree_permute : CollisionFree (permute X σ) ↔ CollisionFree X := by
  constructor
  · intro h i j hij
    simpa [sqDist_permute] using h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
  · exact fun h i j hij => h _ _ (σ.injective.ne hij)

theorem pairSum_permute : pairSum V (permute X σ) = pairSum V X := by
  let f := fun i j => if i = j then (0 : ℝ) else V (sqDist X i j)
  have e (i : Fin N) : (∑ j, f (σ i) (σ j)) = ∑ j, f (σ i) j := Equiv.sum_comp σ _
  have t := Equiv.sum_comp σ (fun i => ∑ j, f i j)
  simpa only [f, σ.injective.eq_iff, pairSum, sqDist_permute] using
    congrArg (· / 2) ((Finset.sum_congr rfl (fun i _ => e i)).trans t)

theorem pairSum_translation :
    Equivariance.IsTranslationInvariant (N := Fin N) (pairSum V) := by
  intro b Y
  have he : Equivariance.translate b Y = rigid Y 1 b := by
    funext i
    change Y i + b = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Y i + b
    rw [one_mulVec]
  rw [he, pairSum_rigid V Y 1 b (one_mem _)]

theorem pairSum_O3 : Equivariance.IsO3Invariant (N := Fin N) (pairSum V) := by
  intro R hR Y
  have he : Equivariance.applyOrth R Y = rigid Y R 0 := by
    funext i
    change R *ᵥ Y i = R *ᵥ Y i + 0
    rw [add_zero]
  rw [he, pairSum_rigid V Y R 0 hR]

end FormalChemResearch.Common
