import Schur
import Mathlib.Tactic.FinCases

namespace RefinedBMV.Phase5R5
open Matrix
noncomputable section
abbrev Idx := Fin 3
abbrev B3 := Matrix Idx Idx ℂ
abbrev W4 := Idx → Idx → Idx → Idx → ℝ

def edge (B : B3) (i j : Idx) := ‖B i j‖^2
def tri (B : B3) := (B 0 1 * B 1 2 * B 2 0).re
def diagV (B : B3) : V := fun i => (B i i).re
def crossV (W : W4) : V := ![W 0 0 1 2, W 0 1 1 2, W 0 1 2 2]
def edgeM (W : W4) (B : B3) : M3 :=
  let x := edge B 0 1
  let y := edge B 0 2
  let z := edge B 1 2
  !![W 0 0 0 1*x+W 0 0 0 2*y, W 0 0 1 1*x/2, W 0 0 2 2*y/2;
     W 0 0 1 1*x/2, W 0 1 1 1*x+W 1 1 1 2*z, W 1 1 2 2*z/2;
     W 0 0 2 2*y/2, W 1 1 2 2*z/2, W 0 2 2 2*y+W 1 2 2 2*z]
def edgeC (W : W4) (B : B3) : ℝ :=
  let x := edge B 0 1
  let y := edge B 0 2
  let z := edge B 1 2
  (W 0 0 1 1*x^2+W 0 0 2 2*y^2+W 1 1 2 2*z^2)/2 +
    W 0 0 1 2*x*y + W 0 1 1 2*x*z + W 0 1 2 2*y*z

def edgeProd (B : B3) := edge B 0 1 * edge B 0 2 * edge B 1 2

theorem tri_bound (B : B3) (hB : B.IsHermitian) : tri B ^ 2 ≤ edgeProd B := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (B 0 1*B 1 2*B 2 0)) 2
  have h20 : ‖B 2 0‖ = ‖B 0 2‖ := by rw [← hB.apply 2 0, Complex.star_def, Complex.norm_conj]
  simpa [edge, tri, edgeProd, sq_abs, norm_mul, mul_pow, h20, mul_comm, mul_left_comm, mul_assoc] using h

theorem walk_sum (W : W4) (B : B3) (hB : B.IsHermitian) (h0 : ∀ i, W i i i i = 0)
    (s₁ : ∀ i j k l, j < i → W i j k l = W j i k l)
    (s₂ : ∀ i j k l, k < j → W i j k l = W i k j l)
    (s₃ : ∀ i j k l, l < k → W i j k l = W i j l k) :
    (∑ i, ∑ j, ∑ k, ∑ l, (B i j * B j k * B k l * B l i).re * W i j k l) =
      4 * quad (edgeM W B) (crossV W) (diagV B) (edgeC W B) (tri B) := by
  have hd (i : Idx) : ((B i i).re : ℂ) = B i i := by
    apply Complex.ext
    · rfl
    · exact (Complex.conj_eq_iff_im.mp (hB.apply i i)).symm
  have he (i j : Idx) : (edge B i j : ℂ) = B i j * B j i := by
    rw [edge, ← hB.apply j i, Complex.sq_norm, ← Complex.mul_conj]; rfl
  have ht : (tri B : ℂ) = (B 0 1*B 1 2*B 2 0 + B 0 2*B 2 1*B 1 0)/2 := by
    apply Complex.ext <;>
      simp [tri, (hB.apply 1 0).symm, (hB.apply 2 0).symm, (hB.apply 2 1).symm,
        Complex.mul_re, Complex.mul_im] <;> ring
  have hc : (∑ i, ∑ j, ∑ k, ∑ l, B i j * B j k * B k l * B l i * (W i j k l : ℂ)) =
      ((4 * quad (edgeM W B) (crossV W) (diagV B) (edgeC W B) (tri B) : ℝ) : ℂ) := by
    simp (disch := decide) only [Fin.sum_univ_three, h0, s₁, s₂, s₃, Complex.ofReal_zero, mul_zero,
      add_zero, zero_add]
    simp [quad, edgeM, edgeC, crossV, diagV, dotProduct, mulVec, Fin.sum_univ_three, hd, he, ht]
    ring
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] using congrArg Complex.re hc
#print axioms walk_sum
end
end RefinedBMV.Phase5R5
