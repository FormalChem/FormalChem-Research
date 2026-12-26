module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Rhombus

@[expose] public section

set_option synthInstance.maxSize 100000
open GeneralSoundnessKernel GeneralRigidityUniqueness Matrix
namespace MorseAnd2DLJ.Rhombus
noncomputable section

theorem align (X : Config 2 4) (σ : Equiv.Perm (Fin 4)) {a b : ℝ}
    (ha : 26/10 ≤ a) (hb : 95/100 ≤ b)
    (hd : distanceError (relabel σ X) (diamond a b) = 0) :
    congruent X (diamond a b) := by
  have hy : GeneralRigidityUniqueness.centered (diamond a b) := by
    intro i
    fin_cases i <;> norm_num [diamond,Fin.sum_univ_succ] <;> ring
  let Y : Points 2 4 := diamond a b
  have hg : gramLower (1/4) (Yᵀ * Y) := by
    intro v
    have e : quadratic (Yᵀ * Y) v = a/2*(v 0)^2+b/2*(v 1)^2 := by
      simp only [quadratic, dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
      norm_num [Y, diamond, Fin.sum_univ_succ]
      linarith only [congrArg (fun x => x*(v 0)^2) (Real.sq_sqrt (show 0 ≤ a by linarith)),
        congrArg (fun x => x*(v 1)^2) (Real.sq_sqrt (show 0 ≤ b by linarith))]
    rw [e]
    simp only [dotProduct,Fin.sum_univ_two]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (v 0)),
      mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (v 1))]
  obtain ⟨Z,hz,_,hn⟩ := procrustes_glue_of_distance_bound X Y σ (Dmax:=0) (R:=0)
    hy hg (by rw [show distanceError (relabel σ X) Y = 0 from hd]; norm_num)
    le_rfl (by norm_num) le_rfl (by norm_num)
  have e : Z = Y := by
    ext i j
    have le : ((Z-Y) i j)^2 ≤ frobSq (Z-Y) := by
      refine (Finset.single_le_sum (f := fun k => ((Z-Y) i k)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun k => ∑ l, ((Z-Y) k l)^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [frobNorm,Real.sqrt_le_iff] at hn
    rw [Matrix.sub_apply] at le
    nlinarith [hn.2]
  rw [e] at hz
  exact hz

theorem common {X Y Z : Points 2 4} (hx : congruent X Z) (hy : congruent Y Z) :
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
    congrArg (fun A : Points 2 4 => A (τ.symm i)) (hg.trans hh.symm)
  rw [τ.apply_symm_apply] at t
  suffices e : X (σ (τ.symm i)) ᵥ* (Q * Rᵀ) + (g.translation-h.translation) ᵥ* Rᵀ = Y i from
    congrFun e j
  rw [← vecMul_vecMul, ← add_vecMul, ← add_sub_assoc, t, add_sub_cancel_right,
    vecMul_vecMul, hr, vecMul_one]
end
end MorseAnd2DLJ.Rhombus
