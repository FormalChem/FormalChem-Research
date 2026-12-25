module

public import FormalChemResearch.RefinedBMV.Reduction
public import FormalChemResearch.RefinedBMV.Words

public section
namespace FormalChemResearch.RefinedBMV
open Matrix Complex
open scoped ComplexOrder
variable {B : Mat 3}

private theorem diagonal_im (hb : B.PosSemidef) (i : Fin 3) : (B i i).im = 0 :=
  (Complex.nonneg_iff.mp hb.diag_nonneg).2.symm

private theorem principal (hb : B.PosSemidef) (i j : Fin 3) :
    normSq (B i j) ≤ (B i i).re * (B j j).re := by
  have h := (Complex.nonneg_iff.mp (hb.submatrix ![i,j]).det_nonneg).1
  rw [det_fin_two] at h
  change 0 ≤ (B i i * B j j - B i j * B j i).re at h
  rw [← hb.isHermitian.apply j i] at h
  simpa [Complex.mul_re, Complex.normSq_apply, diagonal_im hb, sub_nonneg,
    Complex.star_def, sub_neg_eq_add] using h

private theorem triple_bound (B : Mat 3) (hb : B.PosSemidef) :
    (B 0 1 * B 1 2 * B 2 0).re^2 ≤ normSq (B 1 2) * normSq (B 0 2) * normSq (B 0 1) := by
  have h (z : ℂ) : z.re^2 ≤ normSq z := by
    rw [normSq_apply]
    nlinarith [sq_nonneg z.im]
  apply (h _).trans_eq
  rw [map_mul,map_mul,← hb.isHermitian.apply 2 0,Complex.star_def,normSq_conj]
  ring

set_option maxHeartbeats 1000000 in
private theorem determinant_bound (hb : B.PosSemidef) :
    (B 0 0).re * normSq (B 1 2) + (B 1 1).re * normSq (B 0 2) +
    (B 2 2).re * normSq (B 0 1) ≤
    (B 0 0).re * (B 1 1).re * (B 2 2).re + 2 * (B 0 1 * B 1 2 * B 2 0).re := by
  have h := (Complex.nonneg_iff.mp hb.det_nonneg).1
  rw [det_fin_three] at h
  simp only [← hb.isHermitian.apply 2 0, ← hb.isHermitian.apply 1 0,
    ← hb.isHermitian.apply 2 1, Complex.star_def, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, diagonal_im hb,
    normSq_apply] at h ⊢
  linarith only [h]

theorem psd_orbit_of_charts {w : Weight} (hw : ∀ i, 0 ≤ w i) {g : Gaps}
    (cert : ∀ q i, ChartBound g w q i) (hb : B.PosSemidef) :
    0 ≤ orbit w (B 0 0).re (B 1 1).re (B 2 2).re
      (normSq (B 1 2)) (normSq (B 0 2)) (normSq (B 0 1)) (B 0 1 * B 1 2 * B 2 0).re := by
  have hd (i : Fin 3) : 0 ≤ (B i i).re := (Complex.nonneg_iff.mp hb.diag_nonneg).1
  exact orbit_of_charts hw cert (hd 0) (hd 1) (hd 2) (normSq_nonneg _) (normSq_nonneg _)
    (normSq_nonneg _) (principal hb 1 2) (principal hb 0 2) (principal hb 0 1)
    (triple_bound B hb) (determinant_bound hb)

end FormalChemResearch.RefinedBMV
