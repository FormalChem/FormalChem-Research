module

public import FormalChemResearch.RefinedBMV.Spectral
public import FormalChemResearch.RefinedBMV.Words

public section
namespace FormalChemResearch.RefinedBMV
open Matrix FormalChem.Foundations.HoffmanWielandt
open scoped ComplexOrder ComplexConjugate
variable {d : ℕ} {A B : Mat d}

theorem scalar_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℕ) :
    (r+1 : ℝ)*a*b^r ≤ a^(r+1)+r*b^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ,pow_succ _ (r+1),pow_succ _ (r+1),pow_succ b r]
    rw [pow_succ b r] at ih
    nlinarith only [mul_le_mul_of_nonneg_left ih ha,
      mul_nonneg (mul_nonneg (show 0 ≤ (r:ℝ)+1 by positivity) (pow_nonneg hb r)) (sq_nonneg (a-b))]

private theorem paired_diagonal (U V : unitary (Mat d)) (x y : Fin d → ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U (diagonal x) *
      Unitary.conjStarAlgAut ℂ _ V (diagonal y)).trace =
    (diagonal x * ((star U * V : unitary _) : Mat d) * diagonal y *
      ((star U * V : unitary _) : Mat d)ᴴ).trace := by
  rw [Unitary.conjStarAlgAut_apply,Unitary.conjStarAlgAut_apply]
  rw [show ((star U * V : unitary _) : Mat d) = (U : Mat d)ᴴ * V by rfl]
  simp only [star_eq_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [trace_mul_comm (U : Mat d)]
  simp only [Matrix.mul_assoc]

theorem trace_power_pair (ha : A.IsHermitian) (hb : B.IsHermitian) (p q : ℕ) :
    (A^p * B^q).trace.re =
      ∑ i, ∑ j, overlap ha.eigenvectorUnitary hb.eigenvectorUnitary i j *
        (ha.eigenvalues i ^ p * hb.eigenvalues j ^ q) := by
  conv_lhs => rw [ha.spectral_theorem,hb.spectral_theorem,← map_pow,← map_pow,
    diagonal_pow,diagonal_pow,paired_diagonal]
  rw [trace,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,conjTranspose_apply,Complex.star_def]
  simp only [Pi.pow_apply,Function.comp_apply,overlap]
  generalize (((star ha.eigenvectorUnitary * hb.eigenvectorUnitary : unitary _) : Mat d) i j) = z
  change (((ha.eigenvalues i : ℂ)^p*z*(hb.eigenvalues j : ℂ)^q*conj z).re) = _
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← Complex.ofReal_pow,← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem trace_young (ha : A.PosSemidef) (hb : B.PosSemidef) (r : ℕ) :
    (r+1 : ℝ)*(A * B^r).trace.re ≤ (A^(r+1)).trace.re + r*(B^(r+1)).trace.re := by
  have h := trace_power_pair ha.isHermitian hb.isHermitian 1 r
  have u := trace_power_pair ha.isHermitian hb.isHermitian (r+1) 0
  have v := trace_power_pair ha.isHermitian hb.isHermitian 0 (r+1)
  simp only [pow_zero,pow_one,mul_one,one_mul] at h u v
  rw [h,u,v]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hw : 0 ≤ overlap ha.isHermitian.eigenvectorUnitary hb.isHermitian.eigenvectorUnitary i j :=
    sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left
    (scalar_young (ha.eigenvalues_nonneg i) (hb.eigenvalues_nonneg j) r) hw]

end FormalChemResearch.RefinedBMV
