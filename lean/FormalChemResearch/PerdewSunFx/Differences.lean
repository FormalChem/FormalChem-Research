module

public import FormalChemResearch.PerdewSunFx.Laguerre

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
noncomputable section

/-- An iterated backward difference, written with increasing sample indices. -/
@[expose] def diff (n : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), (-1:ℝ)^k * (n.choose k : ℝ) * f k

theorem diff_step (n : ℕ) (f : ℕ → ℝ) :
    diff (n+1) f = diff n (fun k => f k - f (k+1)) := by
  unfold diff
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  have e : (∑ k ∈ range (n+1), (-1:ℝ)^(k+1)*n.choose (k+1)*f (k+1)) + f 0 =
      ∑ k ∈ range (n+1), (-1:ℝ)^k*n.choose k*f k := by
    have h := sum_range_succ' (fun k => (-1:ℝ)^k*n.choose k*f k) (n+1)
    rw [sum_range_succ] at h
    simpa using h.symm
  have h : (∑ k ∈ range (n+1), (-1:ℝ)^(k+1)*n.choose k*f (k+1)) =
      -(∑ k ∈ range (n+1), (-1:ℝ)^k*n.choose k*f (k+1)) := by
    simp [pow_succ]
  linarith

theorem diff_choose (n t j : ℕ) (hj : j ≤ n) :
    diff n (fun k => ((t+k).choose j:ℝ)) = if j = n then (-1:ℝ)^n else 0 := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    simp [diff,this]
  | succ n ih =>
    rw [diff_step]
    cases j with
    | zero => simp [diff]
    | succ j =>
      have e (k : ℕ) : ((t+k).choose (j+1):ℝ) - (t+(k+1)).choose (j+1) =
          -((t+k).choose j:ℝ) := by
        rw [← Nat.add_assoc,Nat.choose_succ_succ,Nat.cast_add]
        ring
      simp_rw [e]
      have he : diff n (fun k => -((t+k).choose j:ℝ)) = -diff n (fun k => ((t+k).choose j:ℝ)) :=
        by simp [diff]
      rw [he,ih j (by omega)]
      by_cases h : j = n <;> simp [pow_succ,h]

theorem factorial_ratio {n k : ℕ} (hk : k ≤ n) (j : ℕ) :
    ((n+3).choose (n-k):ℝ) / k.factorial * (k+3+j).factorial =
      ((n+3).factorial:ℝ)/n.factorial * j.factorial * n.choose k * (j+3+k).choose j := by
  have f (a b : ℕ) (h : b ≤ a) :
      (a.choose b:ℝ) * b.factorial * (a-b).factorial = a.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have a := f (n+3) (n-k) (by omega)
  have b := f n k hk
  have c := f (k+3+j) j (by omega)
  rw [show n+3-(n-k) = k+3 by omega] at a
  rw [Nat.add_sub_cancel] at c
  rw [show j+3+k = k+3+j by omega,← c,← a]
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
  have hp : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp
  rw [← b]
  ring

end
end FormalChemResearch.PerdewSunFx.D128
