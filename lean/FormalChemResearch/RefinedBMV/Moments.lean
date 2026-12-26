module

public import FormalChemResearch.RefinedBMV.Words
public import FormalChemResearch.RefinedBMV.Spectral

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {A B : Mat d}

def moment (A B : Mat d) (x : ℝ) : ℝ := (A ^ x * B).trace.re

theorem moment_nat (ha : A.PosSemidef) (B : Mat d) (n : ℕ) :
    moment A B n = (A ^ n * B).trace.re := by
  rw [moment,CFC.rpow_natCast _ _ ha.nonneg]

theorem moment_nonneg (_ha : A.PosSemidef) (hb : B.PosSemidef) (x : ℝ) :
    0 ≤ moment A B x := by
  exact trace_pair_nonneg (show 0 ≤ A ^ x by cfc_tac).posSemidef hb

theorem moment_measure (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ (w : Fin d → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ x : ℝ, moment A B x = ∑ i, w i * ha.isHermitian.eigenvalues i ^ x := by
  let U : Mat d := ha.isHermitian.eigenvectorUnitary
  let D := Uᴴ * B * U
  have hd : D.PosSemidef := hb.conjTranspose_mul_mul_same U
  refine ⟨fun i => (D i i).re,fun i => (Complex.nonneg_iff.mp hd.diag_nonneg).1, ?_⟩
  intro x
  rw [moment,CFC.rpow_def,cfc_nnreal_eq_real _ _ ha.nonneg,ha.isHermitian.cfc_eq,
    IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_assoc _ _ B, Matrix.mul_assoc, Matrix.trace_mul_comm U,
    Matrix.mul_assoc]
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.diag_apply, Matrix.diagonal_mul, D, U, Complex.mul_re,
    max_eq_left (ha.eigenvalues_nonneg i), Matrix.star_eq_conjTranspose]
  exact mul_comm _ _

private theorem holder_mix {w a : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑ i, w i * a i ^ (x*p+y*q)) ≤
      (∑ i, w i * a i ^ x)^p * (∑ i, w i * a i ^ y)^q := by
  have hc : Real.HolderConjugate p⁻¹ q⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ hp).mpr (by linarith), by simpa⟩
  have h (i : Fin d) (z : ℝ) := mul_nonneg (hw i) (Real.rpow_nonneg (ha i) z)
  have e := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hc
    (f := fun i => (w i * a i^x)^p) (g := fun i => (w i * a i^y)^q)
    (fun i _ => Real.rpow_nonneg (h i x) _) (fun i _ => Real.rpow_nonneg (h i y) _)
  simp only [one_div,inv_inv,Real.rpow_rpow_inv (h _ x) hp.ne',
    Real.rpow_rpow_inv (h _ y) hq.ne'] at e
  refine le_trans (Finset.sum_le_sum fun i _ => le_of_eq ?_) e
  rw [Real.mul_rpow (hw i) (Real.rpow_nonneg (ha i) x),
    Real.mul_rpow (hw i) (Real.rpow_nonneg (ha i) y),mul_mul_mul_comm,
    ← Real.rpow_add_of_nonneg (hw i) hp.le hq.le, hs,Real.rpow_one,
    ← Real.rpow_mul (ha i),← Real.rpow_mul (ha i),
    ← Real.rpow_add_of_nonneg (ha i) (mul_nonneg hx hp.le) (mul_nonneg hy hq.le)]

theorem moment_split (ha : A.PosSemidef) (hb : B.PosSemidef) (i n m : ℕ) (hm : 0 < m) :
    moment A B (((i+n : ℕ) : ℝ)/(m+1 : ℕ)) ^ (m+1) ≤
      moment A B i * moment A B ((n : ℝ)/m)^m := by
  obtain ⟨w,hw,e⟩ := moment_measure ha hb
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let p := 1/((m:ℝ)+1)
  let q := (m:ℝ)/((m:ℝ)+1)
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have h := holder_mix hw ha.eigenvalues_nonneg hp hq
    (by unfold p q; field_simp; ring) (Nat.cast_nonneg i) (show 0 ≤ (n : ℝ)/m by positivity)
  rw [← e,← e,← e,show (i:ℝ)*p + n/m*q = ((i+n:ℕ):ℝ)/(m+1:ℕ) by
    push_cast; unfold p q; field_simp] at h
  refine (pow_le_pow_left₀ (moment_nonneg ha hb _) h (m+1)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (moment_nonneg ha hb _),
    ← Real.rpow_mul_natCast (moment_nonneg ha hb _),
    show p*((m+1:ℕ):ℝ) = 1 by push_cast; unfold p; field_simp,
    show q*((m+1:ℕ):ℝ) = m by push_cast; unfold q; field_simp,
    Real.rpow_one,Real.rpow_natCast]

end
end FormalChemResearch.RefinedBMV
