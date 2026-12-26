module

public import Mathlib

@[expose] public section
namespace FormalChemResearch.RefinedBMV
noncomputable section
open Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {d : ℕ}

/-- Partition words with n copies of A and m copies of B by their first letter. -/
def wordSum (A B : Mat d) : ℕ → ℕ → Mat d
  | 0, m => B^m
  | n+1, 0 => A^(n+1)
  | n+1, m+1 => A * wordSum A B n (m+1) + B * wordSum A B (n+1) m
termination_by n m => n+m

def average (A B : Mat d) (n m : ℕ) : ℝ :=
  (wordSum A B n m).trace.re / (Nat.choose (n+m) m : ℝ)

def ConjectureE (d n m : ℕ) : Prop :=
  ∀ A B : Mat d, A.PosSemidef → B.PosSemidef →
    ((A ^ ((n : ℝ)/m) * B)^m).trace.re ≤ average A B n m

def ConjectureL (d n m : ℕ) : Prop :=
  ∀ A B : Mat d, A.IsHermitian → B.IsHermitian →
    (exp (n • A + m • B)).trace.re ≤ average (exp A) (exp B) n m

def continuousDefect (m : ℕ) (H B : Mat d) : ℝ :=
  iteratedDeriv m (fun t : ℝ => (exp (H + t • B)).trace.re) 0 -
    ((exp ((m : ℝ)⁻¹ • H) * B)^m).trace.re

theorem word_swap (A B : Mat d) (n m : ℕ) : wordSum A B n m = wordSum B A m n := by
  induction n generalizing m with
  | zero => cases m <;> simp [wordSum]
  | succ n ih =>
    induction m with
    | zero => simp [wordSum]
    | succ m jh => rw [wordSum, wordSum.eq_3 B A, ih, jh, add_comm]

theorem average_swap (A B : Mat d) (n m : ℕ) : average A B n m = average B A m n := by
  unfold average
  rw [word_swap, Nat.add_comm n m, Nat.choose_symm_add]

theorem conjectureL_swap {n m : ℕ} (h : ConjectureL d n m) : ConjectureL d m n := by
  intro A B ha hb
  rw [average_swap, add_comm]
  exact h B A hb ha

theorem word_commute {A B : Mat d} (hc : Commute A B) (n m : ℕ) :
    wordSum A B n m = (n+m).choose m • (A^n * B^m) := by
  induction n generalizing m with
  | zero => simp [wordSum]
  | succ n ih =>
    induction m with
    | zero => simp [wordSum]
    | succ m jh =>
      rw [wordSum, ih, jh, mul_smul_comm, mul_smul_comm, ← Matrix.mul_assoc, ← pow_succ',
        ← Matrix.mul_assoc, (hc.pow_left (n+1)).eq.symm, Matrix.mul_assoc, ← pow_succ',
        ← add_smul, add_comm ((n+(m+1)).choose (m+1)), Nat.add_succ (n+1) m,
        Nat.choose_succ_succ' (n+1+m) m, Nat.succ_add n m, Nat.add_succ n m]

theorem even_spread_commute {A B : Mat d} (ha : A.PosSemidef) (hc : Commute A B)
    (n m : ℕ) (hm : 0 < m) :
    ((A ^ ((n : ℝ)/m) * B)^m).trace.re = average A B n m := by
  have hA : 0 ≤ A := ha.nonneg
  have he : Commute (A ^ ((n : ℝ)/m)) B := hc.cfc_nnreal _
  have hp : (A ^ ((n : ℝ)/m))^m = A^n := by
    rw [← CFC.rpow_natCast _ m, CFC.rpow_rpow_of_exponent_nonneg _ _ _
      (by positivity) (by positivity) hA, div_mul_cancel₀ _ (by positivity), CFC.rpow_natCast _ _ hA]
  have hpos : 0 < ((n+m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ n+m)
  rw [he.mul_pow, hp, average, word_commute hc, Matrix.trace_smul, ← Complex.reCLM_apply, ← Complex.reCLM_apply, map_nsmul, Complex.reCLM_apply,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

end
end FormalChemResearch.RefinedBMV
