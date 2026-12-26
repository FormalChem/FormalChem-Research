module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Taylor

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Matrix
theorem sameDistance {n : ℕ} (X : Points 2 n) (σ : Equiv.Perm (Fin n)) (g : RigidMotion 2) (a b : Fin n) :
    sqDist (g.act (GeneralRigidityUniqueness.relabel σ X)) a b = sqDist X (σ a) (σ b) := by
  let Y := GeneralRigidityUniqueness.relabel σ X
  let Q : OrthogonalMatrix 2 := g.orthogonal
  have hQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp g.orthogonal.property
  have he : GeneralRigidityUniqueness.gram (Y * Q) = GeneralRigidityUniqueness.gram Y := by
    rw [GeneralRigidityUniqueness.gram,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Q,hQ,Matrix.one_mul,GeneralRigidityUniqueness.gram]
  have formula (Z : Points 2 n) (i j : Fin n) :
      sqDist Z i j = GeneralRigidityUniqueness.gram Z i i + GeneralRigidityUniqueness.gram Z j j - 2*GeneralRigidityUniqueness.gram Z i j := by
    simp only [sqDist,GeneralRigidityUniqueness.gram,Matrix.mul_apply,transpose_apply,Fin.sum_univ_two]
    ring
  have same (i j : Fin n) : sqDist (g.act Y) i j = sqDist Y i j := by
    change sqDist (GeneralRigidityUniqueness.translate g.translation (Y*Q)) i j = _
    rw [show sqDist (GeneralRigidityUniqueness.translate g.translation (Y*Q)) i j = sqDist (Y*Q) i j by
      simp only [GeneralRigidityUniqueness.translate,of_apply,sqDist,add_sub_add_right_eq_sub],formula,he,← formula]
  exact same a b


/-- Orthogonal Procrustes with the original labels retained. -/
theorem align_planar {n : ℕ} (X Y : Points 2 n) {lam δ R : ℝ}
    (cond : gramLower lam ((GeneralRigidityUniqueness.center Y)ᵀ * GeneralRigidityUniqueness.center Y))
    (hd : distanceError X Y ≤ 2*δ^2) (pd : 0 ≤ δ) (gap : δ < lam) (pr : 0 ≤ R)
    (rad : δ^2 ≤ 2*R^2*(lam-δ)) :
    ∃ Z : Points 2 n, congruent X Z ∧ rigidSlice Y (Z-Y) ∧ frobSq (Z-Y) ≤ R^2 ∧
      ∀ i j, sqDist Z i j = sqDist X i j := by
  let A := GeneralRigidityUniqueness.center X
  let B := GeneralRigidityUniqueness.center Y
  have ca : centered A := centered_center _
  have cb : centered B := centered_center _
  obtain ⟨Q,hQ,hmax⟩ := exists_orthogonal_procrustes A B
  have small : frobNorm (GeneralRigidityUniqueness.gram A - GeneralRigidityUniqueness.gram B) ≤ δ := by
    obtain ⟨f,e⟩ := gram_frob_le_half_dist_sq A B ca cb
    have eq : distanceError A B = distanceError X Y := by
      simp only [A,B,GeneralRigidityUniqueness.center,GeneralRigidityUniqueness.translate,
        distanceError,sqDist,of_apply,add_sub_add_right_eq_sub]
    rw [frobNorm,Real.sqrt_le_iff]
    exact ⟨pd,by linarith only [f,e,eq,hd]⟩
  have s := (procrustes_orthogonal_to_rigid_motions A B Q ca cb hQ hmax).1
  have b := procrustes_gram_bound A B Q hQ hmax cond small gap pr rad
  let W := A * Q
  let Z := GeneralRigidityUniqueness.translate (-centerShift Y) W
  let g : RigidMotion 2 := ⟨⟨Q,hQ⟩,(centerShift X) ᵥ* Q - centerShift Y⟩
  have act : g.act (GeneralRigidityUniqueness.relabel (Equiv.refl _) X) = Z := by
    ext i j
    change (∑ a, X i a * Q a j) + ((∑ a, centerShift X a * Q a j) - centerShift Y j) =
      (∑ a, (X i a + centerShift X a) * Q a j) + -centerShift Y j
    simp only [add_mul,Finset.sum_add_distrib]
    ring
  have diff : Z-Y = W-GeneralRigidityUniqueness.center Y := by
    ext i j
    simp only [Z,GeneralRigidityUniqueness.translate,GeneralRigidityUniqueness.center,of_apply,Matrix.sub_apply,Pi.neg_apply]
    ring
  refine ⟨Z,⟨Equiv.refl _,g,act⟩,?_,?_,?_⟩
  · rw [diff]
    refine ⟨s.1,?_⟩
    have e : (W-GeneralRigidityUniqueness.center Y)ᵀ * GeneralRigidityUniqueness.center Y = (W-GeneralRigidityUniqueness.center Y)ᵀ * Y := by
      ext i j
      simp only [Matrix.mul_apply,transpose_apply]
      conv => lhs; arg 2; ext k; rw [show GeneralRigidityUniqueness.center Y k j =
        Y k j + centerShift Y j from rfl,mul_add]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,s.1 i,zero_mul,add_zero]
    rw [← e]
    exact s.2
  · rw [diff]
    rw [frobNorm,Real.sqrt_le_iff] at b
    exact b.2
  · intro i j
    rw [← act,sameDistance]
    rfl

end
end MorseAnd2DLJ
