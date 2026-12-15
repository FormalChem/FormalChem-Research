import Foundation
import Weights

namespace RefinedBMV.Phase7H
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

abbrev I := Fin 3
abbrev V := I → ℝ
abbrev B3 := Matrix I I ℂ
abbrev Table := I → I → I → I → I → ℝ

def weights (W : Table) : Weights :=
  ⟨W 1 2 2 2 2,
   W 1 1 2 2 2,
   W 1 1 1 2 2,
   W 1 1 1 1 2,
   W 0 2 2 2 2,
   W 0 1 2 2 2,
   W 0 1 1 2 2,
   W 0 1 1 1 2,
   W 0 1 1 1 1,
   W 0 0 2 2 2,
   W 0 0 1 2 2,
   W 0 0 1 1 2,
   W 0 0 1 1 1,
   W 0 0 0 2 2,
   W 0 0 0 1 2,
   W 0 0 0 1 1,
   W 0 0 0 0 2,
   W 0 0 0 0 1⟩

def kernels (n : ℕ) (a : V) : Table :=
  fun i j k l r => deltaKernel n 5 ![a i,a j,a k,a l,a r]

def slots (n : ℕ) (a : V) : Weights := weights (kernels n a)

theorem slots_nonneg (n : ℕ) (a : V) (ha : ∀ i, 0 ≤ a i) : (slots n a).Nonneg := by
  have h (i j k l r : I) : 0 ≤ kernels n a i j k l r := by
    apply deltaKernel_nonneg n 5 (by decide)
    intro p
    fin_cases p <;> exact ha _
  exact ⟨h 1 2 2 2 2,
    h 1 1 2 2 2,
    h 1 1 1 2 2,
    h 1 1 1 1 2,
    h 0 2 2 2 2,
    h 0 1 2 2 2,
    h 0 1 1 2 2,
    h 0 1 1 1 2,
    h 0 1 1 1 1,
    h 0 0 2 2 2,
    h 0 0 1 2 2,
    h 0 0 1 1 2,
    h 0 0 1 1 1,
    h 0 0 0 2 2,
    h 0 0 0 1 2,
    h 0 0 0 1 1,
    h 0 0 0 0 2,
    h 0 0 0 0 1⟩

def tri (B : B3) := (B 0 1 * B 1 2 * B 2 0).re

def matrixSum (w : Weights) (B : B3) :=
  orbitSum w (B 0 0).re (B 1 1).re (B 2 2).re (‖B 1 2‖^2) (‖B 0 2‖^2) (‖B 0 1‖^2) (tri B)

set_option maxHeartbeats 12000000 in
theorem walk_sum (W : Table) (B : B3) (hB : B.IsHermitian) (h0 : ∀ i, W i i i i i = 0)
    (s0 : ∀ i j k l r, j < i → W i j k l r = W j i k l r)
    (s1 : ∀ i j k l r, k < j → W i j k l r = W i k j l r)
    (s2 : ∀ i j k l r, l < k → W i j k l r = W i j l k r)
    (s3 : ∀ i j k l r, r < l → W i j k l r = W i j k r l)
    : (∑ i, ∑ j, ∑ k, ∑ l, ∑ r, (B i j * B j k * B k l * B l r * B r i).re * W i j k l r) =
      5 * matrixSum (weights W) B := by
  have hd (i : I) : ((B i i).re : ℂ) = B i i := by
    apply Complex.ext
    · rfl
    · exact (Complex.conj_eq_iff_im.mp (hB.apply i i)).symm
  have he (i j : I) : ((‖B i j‖ : ℝ) : ℂ)^2 = B i j * B j i := by
    rw [pair_norm B hB i j, Complex.ofReal_pow]
  have ht : (tri B : ℂ) = (B 0 1*B 1 2*B 2 0 + B 0 2*B 2 1*B 1 0)/2 := by
    apply Complex.ext <;>
      simp [tri, (hB.apply 1 0).symm, (hB.apply 2 0).symm, (hB.apply 2 1).symm,
        Complex.mul_re, Complex.mul_im] <;> ring
  have hc : (∑ i, ∑ j, ∑ k, ∑ l, ∑ r, B i j * B j k * B k l * B l r * B r i * (W i j k l r : ℂ)) =
      ((5 * matrixSum (weights W) B : ℝ) : ℂ) := by
    simp (disch := decide) only [Fin.sum_univ_three, h0, s0, s1, s2, s3, Complex.ofReal_zero, mul_zero,
      add_zero, zero_add]
    simp [orbitSum, matrixSum, weights, hd, he, ht]
    ring
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] using congrArg Complex.re hc

private theorem sum_cons {U : Type} [Fintype U] {k : ℕ} (f : (Fin (k+1) → U) → ℝ) :
    ∑ p, f p = ∑ i, ∑ q : Fin k → U, f (Fin.cons i q) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => U)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sum_five {U : Type} [Fintype U] (f : (Fin 5 → U) → ℝ) :
    ∑ p, f p = ∑ i, ∑ j, ∑ k, ∑ l, ∑ r, f ![i,j,k,l,r] := by
  simp [sum_cons, show (default : Fin 0 → U) = ![] from Subsingleton.elim _ _]

theorem paths_eq_quintic (n : ℕ) (a : V) (ha : ∀ i, 0 ≤ a i) (B : B3) (hB : B.IsHermitian) :
    (∑ p : Fin 5 → I, (pathWeight B p).re * deltaKernel n 5 (a ∘ p)) =
    5 * matrixSum (slots n a) B := by
  have hw (i j k l r : I) : pathWeight B ![i,j,k,l,r] = B i j * B j k * B k l * B l r * B r i := by
    rw [pathWeight, Fin.prod_univ_five]; rfl
  have hh (i j k l r : I) : deltaKernel n 5 (a ∘ ![i,j,k,l,r]) = kernels n a i j k l r := by
    unfold kernels; congr 1; funext p; fin_cases p <;> rfl
  rw [sum_five]
  simp only [hw, hh]
  apply walk_sum _ _ hB
  · intro i
    unfold kernels
    rw [show (![a i,a i,a i,a i,a i] : Fin 5 → ℝ) = fun _ => a i by funext s; fin_cases s <;> rfl]
    exact deltaKernel_const n 5 (by decide) _ (ha i)
  · intro i j k l r _
    have he : ![a i,a j,a k,a l,a r] ∘ Equiv.swap (0 : Fin 5) 1 = ![a j,a i,a k,a l,a r] := by
      funext t; fin_cases t <;> simp [Equiv.swap_apply_def]
    simpa only [kernels, he] using
      (deltaKernel_perm n 5 ![a i,a j,a k,a l,a r] (Equiv.swap 0 1)).symm
  · intro i j k l r _
    have he : ![a i,a j,a k,a l,a r] ∘ Equiv.swap (1 : Fin 5) 2 = ![a i,a k,a j,a l,a r] := by
      funext t; fin_cases t <;> simp [Equiv.swap_apply_def]
    simpa only [kernels, he] using
      (deltaKernel_perm n 5 ![a i,a j,a k,a l,a r] (Equiv.swap 1 2)).symm
  · intro i j k l r _
    have he : ![a i,a j,a k,a l,a r] ∘ Equiv.swap (2 : Fin 5) 3 = ![a i,a j,a l,a k,a r] := by
      funext t; fin_cases t <;> simp [Equiv.swap_apply_def]
    simpa only [kernels, he] using
      (deltaKernel_perm n 5 ![a i,a j,a k,a l,a r] (Equiv.swap 2 3)).symm
  · intro i j k l r _
    have he : ![a i,a j,a k,a l,a r] ∘ Equiv.swap (3 : Fin 5) 4 = ![a i,a j,a k,a r,a l] := by
      funext t; fin_cases t <;> simp [Equiv.swap_apply_def]
    simpa only [kernels, he] using
      (deltaKernel_perm n 5 ![a i,a j,a k,a l,a r] (Equiv.swap 3 4)).symm

end
end RefinedBMV.Phase7H
