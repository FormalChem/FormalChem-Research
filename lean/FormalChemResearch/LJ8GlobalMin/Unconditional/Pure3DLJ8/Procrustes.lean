module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8RigidityUniqueness

@[expose] public section
set_option warningAsError false

/-! Procrustes estimates at the exact v2 constants. The certified radius
for these data is 1/25. The distance cutoff and the reference error are
both bounds on sums of squares. -/

open Matrix LJ8RigidityUniqueness
open LJ8SoundnessKernel (Edge)
namespace Pure3DLJ8.V2
noncomputable section

def lambda : ℝ := 7150837 / 8388608
def epsilon : ℝ :=
  74029607821642304625319170498898065178964134709 /
  1461501637330902918203684832716283019655932542976
def cutoff : ℝ :=
  58591079415352784125320566345416410366084261 /
  11417981541647679048466287755595961091061972992
def errorSq : ℝ :=
  138649823196980084814625273646057 /
  1461501637330902918203684832716283019655932542976

theorem margins : 0 < epsilon ∧ epsilon < lambda ∧
    epsilon^2 ≤ 2*(1/25 : ℝ)^2*(lambda-epsilon) := by
  norm_num [epsilon,lambda]

theorem distance_margin :
    Real.sqrt cutoff + Real.sqrt errorSq ≤ epsilon * Real.sqrt 2 := by
  have ha : 0 ≤ cutoff := by norm_num [cutoff]
  have hb : 0 ≤ errorSq := by norm_num [errorSq]
  have hc : 2 * Real.sqrt cutoff * Real.sqrt errorSq ≤ 2*epsilon^2-cutoff-errorSq := by
    apply le_of_sq_le_sq _ (by norm_num [epsilon,cutoff,errorSq])
    rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
    norm_num [epsilon,cutoff,errorSq]
  apply le_of_sq_le_sq _ (mul_nonneg margins.1.le (Real.sqrt_nonneg _))
  rw [add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hc]

theorem gram_error (X Y : Points 8) (ref : Edge 8 → ℝ)
    (hx : centered X) (hy : centered Y) (hX : referenceError X ref ≤ cutoff)
    (hY : referenceError Y ref ≤ errorSq) :
    frobNorm (gram X - gram Y) ≤ epsilon := by
  have hg := gram_frob_le_half_dist_sq X Y hx hy
  have hs := hg.1.trans_eq hg.2
  have hD := (distance_error_triangle X Y ref).trans
    (add_le_add (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY))
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hD.trans distance_margin) 2
  have hd0 : 0 ≤ distanceError X Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt hd0, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at he
  exact (Real.sqrt_le_iff).mpr ⟨margins.1.le, by linarith only [he,hs]⟩

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem align (X Y : Points 8) (ref : Edge 8 → ℝ)
    (hx : centered X) (hy : centered Y) (hX : referenceError X ref ≤ cutoff)
    (hY : referenceError Y ref ≤ errorSq) (hg : gramLower lambda (Yᵀ * Y)) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Qᵀ = 1 ∧ rigidSlice Y (X * Q - Y) ∧
      frobNorm (X * Q - Y) ≤ 1/25 := by
  have he := gram_error X Y ref hx hy hX hY
  obtain ⟨Q,hQ,hc⟩ := exists_orthogonal_procrustes X Y hg he margins.2.1
  have heq : gram (X * Q) = gram X := by
    rw [LJ8RigidityUniqueness.gram,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X Q,hQ,Matrix.mul_one]
    rfl
  have hc' : centered (X * Q) := by
    intro a
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    unfold centered at hx
    simp only [← Finset.sum_mul,hx,zero_mul,Finset.sum_const_zero]
  have hsym : ((X * Q)ᵀ * Y)ᵀ = (X * Q)ᵀ * Y := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  refine ⟨Q,hQ,procrustes_orthogonal_to_rigid_motions _ _ hc' hy hsym,?_⟩
  have ht : frobNorm (gram (X * Q) - gram Y) ≤ epsilon := by rwa [heq]
  exact (procrustes_displacement_bound _ _ hg ht margins.2.1 hc).2.2
    (by norm_num) margins.2.2

end
end Pure3DLJ8.V2
