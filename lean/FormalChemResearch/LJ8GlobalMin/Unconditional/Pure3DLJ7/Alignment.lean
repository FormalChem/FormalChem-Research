module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Reduction
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Slice

@[expose] public section
set_option warningAsError false

open Matrix LJ8SoundnessKernel Pure3DSubclusters
open LJ8RigidityUniqueness hiding centered relabel
namespace Pure3DLJ7
noncomputable section

def Near (X : Config 7) := frobSq (X - witness : Config 7) < (1/1000)^2

theorem localized {X : Config 7} (h : Minimizer X) (hr : Region X) :
    distanceError X witness ≤ 1/100000000 := by
  have e := minimizer_upper h
  unfold upper at e
  linarith only [e, support_of_region h hr]

theorem center_witness : LJ8RigidityUniqueness.centered witness := by
  intro k
  fin_cases k <;> norm_num [witness,Fin.sum_univ_succ]

def refMatrix : Points 7 := witness

set_option maxHeartbeats 1500000 in
theorem conditioned : gramLower (1/2)
    (refMatrixᵀ * refMatrix) := by
  intro v
  rw [quadratic, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  norm_num [dotProduct,mulVec,
    refMatrix,witness,Fin.sum_univ_succ]
  linarith only [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

variable {N : ℕ}

theorem gram_rotate (X : Points N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q * Qᵀ = 1) :
    LJ8RigidityUniqueness.gram (X * Q) = LJ8RigidityUniqueness.gram X := by
  rw [LJ8RigidityUniqueness.gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, LJ8RigidityUniqueness.gram]

theorem centered_translate (X : Points N) : LJ8RigidityUniqueness.centered (LJ8RigidityUniqueness.translate (centerShift X) X) := by
  intro a
  by_cases hn : N = 0
  · subst N
    simp
  · have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [LJ8RigidityUniqueness.translate, Matrix.of_apply, centerShift, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn']
    ring

theorem centered_rotate (X : Points N) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hc : LJ8RigidityUniqueness.centered X) : LJ8RigidityUniqueness.centered (X * Q) := by
  intro a
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, hc j, zero_mul]

theorem sqDist_translate (b : Fin 3 → ℝ) (X : Points N) (i j : Fin N) :
    sqDist (LJ8RigidityUniqueness.translate b X) i j = sqDist X i j := by
  change (∑ a : Fin 3, ((X i a + b a) - (X j a + b a)) ^ 2) = _
  simp only [sqDist, add_sub_add_right_eq_sub]


theorem rotate (X : Points N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q * Qᵀ = 1)
    (i j : Fin N) : sqDist (X * Q) i j = sqDist X i j := by
  have e (Y : Points N) : sqDist Y i j = LJ8RigidityUniqueness.gram Y i i - 2 * LJ8RigidityUniqueness.gram Y i j + LJ8RigidityUniqueness.gram Y j j := by
    simp only [sqDist,LJ8RigidityUniqueness.gram,Matrix.mul_apply,transpose_apply,Fin.sum_univ_three]
    ring
  rw [e,e X,gram_rotate X Q hQ]

theorem align {X : Config 7} (h : Minimizer X) (hr : Region X) :
    ∃ Z : Config 7, Minimizer Z ∧ (∀ i j, sqDist Z i j = sqDist X i j) ∧
      Z - witness ∈ LinearMap.ker constraints ∧ Near Z := by
  let T : Points 7 := LJ8RigidityUniqueness.translate (centerShift X) X
  have ht : LJ8RigidityUniqueness.centered T := centered_translate X
  have hb : frobNorm (LJ8RigidityUniqueness.gram T - LJ8RigidityUniqueness.gram witness) ≤ 1/10000 := by
    apply (Real.sqrt_le_iff).mpr
    obtain ⟨hg,hg'⟩ := gram_frob_le_half_dist_sq T witness ht center_witness
    have he : distanceError T witness = distanceError X witness := by
      apply Finset.sum_congr rfl
      intro p _
      rw [show sqDist T p.1 p.2 = sqDist X p.1 p.2 from sqDist_translate _ _ _ _]
    rw [hg',he] at hg
    exact ⟨by norm_num,by linarith only [hg,localized h hr]⟩
  obtain ⟨Q,hq,hc⟩ := exists_orthogonal_procrustes T witness conditioned hb (by norm_num)
  let Z := T * Q
  have hz : LJ8RigidityUniqueness.centered Z := centered_rotate T Q ht
  have he (i j : Fin 7) : sqDist Z i j = sqDist X i j :=
    (rotate T Q hq i j).trans (sqDist_translate _ _ _ _)
  have hd : ljEnergy Z = ljEnergy X := by simp only [ljEnergy,he]
  refine ⟨Z,⟨fun i j hn => (he i j).symm ▸ h.1 i j hn,
    fun Y hy => hd.trans_le (h.2 Y hy)⟩,he,?_,?_⟩
  · apply (slice_iff _).mpr
    apply procrustes_orthogonal_to_rigid_motions Z witness hz center_witness
    simpa only [conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  · have hv : frobNorm (LJ8RigidityUniqueness.gram Z - LJ8RigidityUniqueness.gram witness) ≤ 1/10000 := by
      simpa only [Z,gram_rotate T Q hq] using hb
    have b := (procrustes_displacement_bound (R := 1/2000) Z witness conditioned
      hv (by norm_num) hc).2.2 (by norm_num) (by norm_num)
    exact (Real.sqrt_le_iff.mp b).2.trans_lt (by norm_num)

end
end Pure3DLJ7
