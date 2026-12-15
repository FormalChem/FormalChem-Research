import Conjectures.RefinedBMV.Phase6QmALT.Interpolation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase6QmALT
open scoped Matrix ComplexOrder MatrixOrder
open Matrix
noncomputable section
variable {d m : ℕ}

def betweenBases (U V : Uni d) (Y : Mat d) : Mat d :=
  (U : Mat d)ᴴ * Y * (V : Mat d)

lemma between_star (U V : Uni d) (Y : Mat d) :
    (betweenBases U V Y)ᴴ = betweenBases V U Yᴴ := by
  simp only [betweenBases, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma between_mul (U V W : Uni d) (Y Z : Mat d) :
    betweenBases U V Y * betweenBases V W Z = betweenBases U W (Y * Z) := by
  simp only [betweenBases, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V : Mat d), unitary_right, one_mul]

lemma between_diag (U V : Uni d) (Y Z : Mat d) (b : Fin d → ℂ) (i : Fin d) :
    ∑ j, b j * betweenBases U V Y i j * betweenBases V U Z j i =
      inBasis U (Y * spectralSum V b * Z) i i := by
  have h : betweenBases U V Y * diagonal b * betweenBases V U Z =
      inBasis U (Y * spectralSum V b * Z) := by
    simp only [betweenBases, inBasis_apply, spectralSum, Matrix.mul_assoc]
  rw [← h, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (b j)]

lemma row_sq (U V : Uni d) (Y : Mat d) (i : Fin d) :
    ∑ j, ‖betweenBases U V Y i j‖ ^ 2 = (inBasis U (Y * Yᴴ) i i).re := by
  rw [inBasis_apply]
  change _ = (betweenBases U U (Y * Yᴴ) i i).re
  rw [← between_mul U V, ← between_star, Matrix.mul_apply, Complex.re_sum]
  simp only [conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.sq_norm]

lemma col_sq (U V : Uni d) (Y : Mat d) (i : Fin d) :
    ∑ j, ‖betweenBases U V Y j i‖ ^ 2 = (inBasis V (Yᴴ * Y) i i).re := by
  simpa only [conjTranspose_conjTranspose, ← between_star U V Y, conjTranspose_apply, norm_star]
    using row_sq V U Yᴴ i

lemma spectral_star (W : Uni d) (x : Fin d → ℂ) :
    (spectralSum W x)ᴴ = spectralSum W (star x) := by
  simp only [spectralSum, conjTranspose_mul, diagonal_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma spectral_norm (W : Uni d) (x : Fin d → ℂ) :
    spectralSum W x * (spectralSum W x)ᴴ =
      spectralSum W (fun i => ((‖x i‖ ^ 2 : ℝ) : ℂ)) := by
  apply inBasis_inj W
  rw [map_mul, spectral_star, inBasis_spectralSum, inBasis_spectralSum, inBasis_spectralSum,
    diagonal_mul_diagonal]
  congr 1
  funext i
  simp [RCLike.star_def, Complex.mul_conj, Complex.sq_norm]

lemma spectral_norm' (W : Uni d) (x : Fin d → ℂ) :
    (spectralSum W x)ᴴ * spectralSum W x =
      spectralSum W (fun i => ((‖x i‖ ^ 2 : ℝ) : ℂ)) := by
  simpa only [← spectral_star W x, conjTranspose_conjTranspose, Pi.star_apply, norm_star]
    using spectral_norm W (star x)

lemma diagonal_bound (U W : Uni d) (x : Fin d → ℂ) (hx : ∀ j, ‖x j‖ ≤ 1) (i : Fin d) :
    (inBasis U (spectralSum W (fun j => ((‖x j‖ ^ 2 : ℝ) : ℂ))) i i).re ≤ 1 := by
  have h := between_diag U W 1 1 (fun j => ((‖x j‖ ^ 2 : ℝ) : ℂ)) i
  rw [one_mul, mul_one] at h
  have he : betweenBases W U 1 = (betweenBases U W 1)ᴴ := by rw [between_star, conjTranspose_one]
  rw [← h, Complex.re_sum, he]
  calc
    _ ≤ ∑ j, ‖betweenBases U W 1 i j‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_assoc, conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
        ← Complex.sq_norm, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hx j))
    _ = 1 := by rw [row_sq, conjTranspose_one, one_mul, map_one, one_apply_eq, Complex.one_re]

def path (W : Uni d) (p : Fin d → ℝ) (z : ℂ) : Mat d :=
  spectralSum W (fun i => magnitude (p i) z)

lemma path_one {P : Mat d} (hP : P.PosSemidef) :
    path hP.1.eigenvectorUnitary hP.1.eigenvalues 1 = P := by
  unfold path
  simp_rw [magnitude_one, abs_of_nonneg (hP.eigenvalues_nonneg _)]
  exact decompose hP.1

lemma path_boundary {P : Mat d} (hP : P.PosSemidef) {z : ℂ} (hz : z.re = m) (hm : 1 ≤ m) :
    spectralSum hP.1.eigenvectorUnitary
      (fun i => ((‖magnitude (hP.1.eigenvalues i) z‖ ^ 2 : ℝ) : ℂ)) = P ^ (2 * m) := by
  apply inBasis_inj hP.1.eigenvectorUnitary
  rw [inBasis_spectralSum, map_pow, diagonalize hP.1, diagonal_pow]
  congr 1
  funext i
  rw [Pi.pow_apply, norm_magnitude_nat _ hz hm, abs_of_nonneg (hP.eigenvalues_nonneg i),
    Nat.mul_comm, pow_mul]
  push_cast
  rfl

lemma between_strip (U V W : Uni d) (p : Fin d → ℝ) (i j : Fin d) :
    StripFunction m (fun z => betweenBases U V (path W p z) i j) := by
  have h (z : ℂ) : betweenBases U V (path W p z) =
      ((U : Mat d)ᴴ * (W : Mat d) * diagonal (fun k => magnitude (p k) z)) *
        ((W : Mat d)ᴴ * (V : Mat d)) := by
    simp only [betweenBases, path, spectralSum, Matrix.mul_assoc]
  simp_rw [h]
  have hmul (A B : Mat d) : (A * B) i j = ∑ k, A i k * B k j := Matrix.mul_apply
  simp_rw [hmul, Matrix.mul_diagonal]
  exact StripFunction.sum fun k => ((StripFunction.const _).mul (magnitude_strip (p k))).mul
    (StripFunction.const _)

end
end RefinedBMV.Phase6QmALT
