module

public import FormalChemResearch.RefinedBMV.Words

public section
namespace FormalChemResearch.RefinedBMV
open Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {d : ℕ}

theorem average_commute {A B : Mat d} (hc : Commute A B) (n m : ℕ) :
    average A B n m = (A^n * B^m).trace.re := by
  have hpos : 0 < ((n+m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ n+m)
  rw [average, word_commute hc, Matrix.trace_smul, ← Complex.reCLM_apply, map_nsmul,
    Complex.reCLM_apply, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

theorem exponential_commute {A B : Mat d} (hc : Commute A B) (n m : ℕ) :
    (exp (n • A + m • B)).trace.re = average (exp A) (exp B) n m := by
  let : NormedAlgebra ℚ (Mat d) := NormedAlgebra.restrictScalars ℚ ℂ (Mat d)
  have h : Commute (n • A) (m • B) := (hc.smul_left n).smul_right m
  rw [average_commute hc.exp, NormedSpace.exp_add_of_commute h, NormedSpace.exp_nsmul, NormedSpace.exp_nsmul]

theorem trace_single (A B : Mat d) (n k : ℕ) :
    (A^k * wordSum A B n 1).trace = (n+1) • (A^(k+n) * B).trace := by
  induction n generalizing k with
  | zero => simp [wordSum]
  | succ n ih =>
    rw [wordSum.eq_3,wordSum.eq_2, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc,
      ← pow_succ, ih, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A^k * B),
      ← Matrix.mul_assoc, ← pow_add, Nat.add_comm (n+1) k, Nat.add_right_comm k 1 n,
      Nat.add_assoc k n 1, succ_nsmul _ (n+1)]

theorem average_single (A B : Mat d) (n : ℕ) : average A B n 1 = (A^n * B).trace.re := by
  have h := trace_single A B n 0
  rw [pow_zero,one_mul,zero_add] at h
  rw [average, h, Nat.choose_one_right, ← Complex.reCLM_apply, map_nsmul,
    Complex.reCLM_apply, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

theorem conjectureE_single (d n : ℕ) : ConjectureE d n 1 := by
  intro A B ha _
  rw [average_single, Nat.cast_one,div_one,CFC.rpow_natCast _ _ ha.nonneg,pow_one]

end FormalChemResearch.RefinedBMV
