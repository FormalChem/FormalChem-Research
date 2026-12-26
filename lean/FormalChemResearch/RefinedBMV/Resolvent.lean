module

public import FormalChemResearch.RefinedBMV.Marked

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix PowerSeries
noncomputable section

def geom {R : Type} [CommRing R] (a : R) : PowerSeries R := PowerSeries.mk (fun n => a^n)

theorem geom_rec {R : Type} [CommRing R] (a : R) :
    geom a = 1 + X * (C a * geom a) := by
  ext n
  cases n with
  | zero => simp [geom]
  | succ n => simp [geom,coeff_succ_X_mul,coeff_C_mul,pow_succ']

theorem geom_step {R : Type} [CommRing R] (a : R) (f : PowerSeries R) (n : ℕ) :
    coeff (n+1) (geom a * f) = a * coeff n (geom a * f) + coeff (n+1) f := by
  conv_lhs => rw [geom_rec,add_mul,one_mul,mul_assoc X,mul_assoc (C a),
    map_add,coeff_succ_X_mul,coeff_C_mul,add_comm]

variable {d : ℕ}
def transfer (a : Fin d → ℂ) (B : Mat d) : Matrix (Fin d) (Fin d) (PowerSeries ℂ) :=
  of fun i j => geom (a i) * C (B i j)

theorem transfer_entry (a : Fin d → ℂ) (B : Mat d) (m : ℕ) (i j : Fin d) :
    (transfer a B ^ (m+1)) i j =
      geom (a i) * ∑ k, C (B i k) * (transfer a B ^ m) k j := by
  rw [pow_succ',Matrix.mul_apply,Finset.mul_sum]
  simp only [transfer,of_apply,mul_assoc]

theorem transfer_coeff (a : Fin d → ℂ) (B : Mat d) (n m : ℕ) (i j : Fin d) :
    coeff n ((transfer a B ^ (m+1)) i j) = (wordSum (diagonal a) B n m * B) i j := by
  induction m generalizing n i with
  | zero =>
    cases n with
    | zero => simp [transfer,geom,wordSum]
    | succ n =>
      rw [pow_one,transfer,of_apply,coeff_mul_C,geom,coeff_mk,wordSum.eq_2,
        diagonal_pow,diagonal_mul,Pi.pow_apply]
  | succ m ih =>
    induction n with
    | zero =>
      rw [transfer_entry,coeff_zero_eq_constantCoeff_apply,map_mul,
        show constantCoeff (geom (a i)) = 1 by simp [geom],one_mul,map_sum,
        wordSum.eq_1,pow_succ' B m,Matrix.mul_assoc]
      simp only [Matrix.mul_apply,map_mul,coeff_zero_C,← coeff_zero_eq_constantCoeff_apply,
        ih,wordSum.eq_1]
    | succ n jh =>
      rw [transfer_entry,geom_step,← transfer_entry,jh,map_sum,wordSum.eq_3,Matrix.add_mul,
        Matrix.add_apply,Matrix.mul_assoc,Matrix.diagonal_mul,Matrix.mul_assoc B]
      congr 1
      rw [Matrix.mul_apply]
      simp only [coeff_C_mul,ih]

theorem trace_transfer (a : Fin d → ℂ) (B : Mat d) (n m : ℕ) :
    average (diagonal a) B n (m+1) =
      (coeff n ((transfer a B ^ (m+1)).trace)).re / ((n+m).choose m:ℝ) := by
  rw [average_marked]
  simp only [Matrix.trace,diag_apply,map_sum,transfer_coeff]

end
end FormalChemResearch.RefinedBMV
