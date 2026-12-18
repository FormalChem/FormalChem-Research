import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.FiveCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase7
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {B C : Three}

def sigma (B : Three) : ℝ :=
  (B 0 0).re * ‖B 1 2‖ ^ 2 + (B 1 1).re * ‖B 0 2‖ ^ 2 + (B 2 2).re * ‖B 0 1‖ ^ 2

def diagProd (B : Three) : ℝ := (B 0 0).re * (B 1 1).re * (B 2 2).re

def rho (B : Three) : ℝ := ‖B 0 1‖ * ‖B 1 2‖ * ‖B 0 2‖

def lower (B : Three) : ℝ := max (-rho B) ((sigma B - diagProd B) / 2)

theorem sameData.lower_eq (h : sameData B C) : lower C = lower B := by
  simp only [lower, rho, sigma, diagProd, h.1, h.2]

theorem det_re (hB : B.IsHermitian) :
    B.det.re = diagProd B + 2 * reTriple B - sigma B := by
  have hdiag (i : Fin 3) : (B i i).im = 0 := Complex.conj_eq_iff_im.mp (hB.apply i i)
  rw [det_fin_three]
  simp only [diagProd, reTriple, sigma, (hB.apply 1 0).symm, (hB.apply 2 0).symm,
    (hB.apply 2 1).symm, Complex.star_def, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, hdiag]
  ring

theorem triple_bounds (hB : B.IsHermitian) : |reTriple B| ≤ rho B := by
  have h := Complex.abs_re_le_norm (B 0 1 * B 1 2 * B 2 0)
  have hn : ‖B 2 0‖ = ‖B 0 2‖ := by rw [← hB.apply 2 0, norm_star]
  rw [norm_mul, norm_mul, hn] at h
  exact h

theorem lower_le_triple (hB : B.PosSemidef) : lower B ≤ reTriple B := by
  refine max_le (abs_le.mp (triple_bounds hB.1)).1 ?_
  have h := (Complex.nonneg_iff.mp hB.det_nonneg).1
  rw [det_re hB.1] at h
  linarith

private theorem shifted_det (hB : B.IsHermitian) (t : ℝ) :
    (B + t • (1 : Three)).det.re = B.det.re + t *
      ((B 0 0).re * (B 1 1).re - ‖B 0 1‖ ^ 2 +
       ((B 0 0).re * (B 2 2).re - ‖B 0 2‖ ^ 2) +
       ((B 1 1).re * (B 2 2).re - ‖B 1 2‖ ^ 2)) +
       t^2 * ((B 0 0).re + (B 1 1).re + (B 2 2).re) + t^3 := by
  rw [det_re (hB.add (isHermitian_one.smul (show IsSelfAdjoint t from by simp [IsSelfAdjoint]))),
    det_re hB]
  norm_num [diagProd, sigma, reTriple, Matrix.one_apply]
  ring

/-- In dimension three the principal minors suffice. Positivity of the shifted
determinant for every positive shift excludes each negative eigenvalue. -/
theorem psd_of_minors (hB : B.IsHermitian) (hd : ∀ i, 0 ≤ (B i i).re)
    (hp : ∀ i j, ‖B i j‖ ^ 2 ≤ (B i i).re * (B j j).re) (hdet : 0 ≤ B.det.re) :
    B.PosSemidef := by
  apply hB.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  by_contra! hi
  let t := -hB.eigenvalues i
  have ht : 0 < t := neg_pos.mpr hi
  have hpos : 0 < (B + t • (1 : Three)).det.re := by
    rw [shifted_det hB]
    have h01 := sub_nonneg.mpr (hp 0 1)
    have h02 := sub_nonneg.mpr (hp 0 2)
    have h12 := sub_nonneg.mpr (hp 1 2)
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    positivity
  have hunit : IsUnit (B + t • (1 : Three)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro e
    rw [e, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  apply (spectrum.mem_iff.mp (hB.eigenvalues_mem_spectrum_real i))
  rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]
  simpa only [t, neg_smul, sub_eq_add_neg] using hunit.neg

theorem rank_le_two_of_det_zero (hB : B.IsHermitian) (hz : B.det = 0) : B.rank ≤ 2 := by
  rw [hB.det_eq_prod_eigenvalues, prod_eq_zero_iff] at hz
  obtain ⟨j, _, hj⟩ := hz
  let f : Fin 3 → ℂ := RCLike.ofReal ∘ hB.eigenvalues
  have hn : (univ.filter (fun i => f i ≠ 0)) ⊂ univ :=
    ssubset_univ_iff.mpr fun he =>
      (mem_filter.mp (he.symm ▸ mem_univ j : j ∈ univ.filter (fun i => f i ≠ 0))).2 hj
  have hcard := card_lt_card hn
  rw [card_univ, Fintype.card_fin] at hcard
  have hr : (diagonal f).rank ≤ 2 := by
    rw [rank_diagonal, Fintype.card_subtype]
    omega
  conv_lhs => rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr)

end
end RefinedBMV.Phase7
