module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Candidate

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Matrix
abbrev reference : Points 2 7 := hexagon
theorem invariant7 : SymmetryInvariant (ljEnergy 2 7) := by
  rintro X _ ⟨σ,g,rfl⟩
  unfold ljEnergy
  simp_rw [sameDistance]
  exact (Seven.invariant X σ ljPair (by norm_num [ljPair])).symm

theorem conditioning : gramLower 2 ((GeneralRigidityUniqueness.center reference)ᵀ * GeneralRigidityUniqueness.center reference) := by
  intro v
  have a := Real.sq_sqrt radius_pos.le
  have b := Real.sq_sqrt (show 0 ≤ 3*radiusSq by linarith [radius_pos])
  norm_num [Function.swap,quadratic,dotProduct,mulVec,Matrix.mul_apply,transpose_apply,
    GeneralRigidityUniqueness.center,GeneralRigidityUniqueness.translate,centerShift,reference,
    hexagon,Fin.sum_univ_succ,-Real.sqrt_mul]
  linarith only [congrArg (fun t : ℝ => t*(v 0)^2) a,congrArg (fun t : ℝ => t*(v 1)^2) b,
    mul_le_mul_of_nonneg_right radius_spec.1.1 (sq_nonneg (v 0)),
    mul_le_mul_of_nonneg_right radius_spec.1.1 (sq_nonneg (v 1)),sq_nonneg (v 0),sq_nonneg (v 1)]

theorem common7 {X Y Z : Points 2 7} (hx : congruent X Z) (hy : congruent Y Z) :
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
    congrArg (fun A : Points 2 7 => A (τ.symm i)) (hg.trans hh.symm)
  rw [τ.apply_symm_apply] at t
  suffices e : X (σ (τ.symm i)) ᵥ* (Q * Rᵀ) + (g.translation-h.translation) ᵥ* Rᵀ = Y i from
    congrFun e j
  rw [← vecMul_vecMul, ← add_vecMul, ← add_sub_assoc, t, add_sub_cancel_right,
    vecMul_vecMul, hr, vecMul_one]

end
end MorseAnd2DLJ.Seven

namespace MorseAnd2DLJ
open Seven

theorem lj7_candidate_localization (X : Config 2 7)
    (h : GlobalMinimizer (ljEnergy 2 7) X) (m : mask X = 43868) :
    ∃ Z : Points 2 7, congruent X Z ∧ GlobalMinimizer (ljEnergy 2 7) Z ∧
      rigidSlice reference (Z-reference) ∧ frobSq (Z-reference) ≤ 0 := by
  obtain ⟨Z,c,s,b,_⟩ := align_planar X reference (δ:=0) (R:=0)
    conditioning (by rw [candidate_distances X h m]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Z,c,(congruent_globalMinimizer invariant7 c).mp h,s,by simpa using b⟩

theorem lj7_candidate_shape (X : Config 2 7)
    (h : GlobalMinimizer (ljEnergy 2 7) X) (m : mask X = 43868) :
    congruent X reference := by
  obtain ⟨Z,c,_,_,b⟩ := lj7_candidate_localization X h m
  have t : Z = reference := by
    apply Matrix.ext
    intro i j
    have l : ((Z-reference) i j)^2 ≤ frobSq (Z-reference) := by
      refine (Finset.single_le_sum (f := fun k => ((Z-reference) i k)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun k => ∑ l, ((Z-reference) k l)^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    change (Z i j-reference i j)^2 ≤ frobSq (Z-reference) at l
    nlinarith only [l,b]
  rwa [t] at c

end MorseAnd2DLJ
