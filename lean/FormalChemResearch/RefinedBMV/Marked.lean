module

public import FormalChemResearch.RefinedBMV.WordDerivative

public section
namespace FormalChemResearch.RefinedBMV
open Matrix
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

private theorem marked_derivative (A B : Mat d) (n : ℕ) :
    deriv (fun z : ℂ => ((A+z • B)^(n+1)).trace) =
      fun z => ((n+1:ℕ):ℂ) * ((A+z • B)^n*B).trace := by
  funext z
  have h : HasDerivAt (fun t : ℂ => A+t • B) B z := by
    simpa using ((hasDerivAt_id' z).smul_const B).const_add A
  have e := (traceMap d).hasFDerivAt.comp_hasDerivAt z (h.fun_pow' (n+1))
  refine e.deriv.trans ?_
  rw [map_sum]
  change (∑ i ∈ Finset.range (n+1), ((A+z • B)^(n-i)*B*(A+z • B)^i).trace) = _
  rw [← nsmul_eq_mul,← Finset.card_range (n+1),← Finset.sum_const]
  refine Finset.sum_congr (by rw [Finset.card_range]) fun i hi => ?_
  rw [trace_mul_cycle,← pow_add,Nat.add_sub_of_le (by simpa using Finset.mem_range.mp hi)]

private theorem with_final_letter (A B : Mat d) (n m : ℕ) :
    iteratedDeriv m (fun z : ℂ => ((A+z • B)^(n+m)*B).trace) =
      fun z => (m.factorial : ℂ) * (wordSum (A+z • B) B n m*B).trace := by
  induction m generalizing n with
  | zero =>
    funext z
    cases n <;> simp [wordSum]
  | succ m ih =>
    rw [show n+(m+1) = n+1+m by omega,iteratedDeriv_succ,ih (n+1)]
    funext z
    have h := (traceMap d).hasFDerivAt.comp_hasDerivAt z ((word_derivative A B n m z).mul_const B)
    change HasDerivAt (fun t : ℂ => (wordSum (A+t • B) B (n+1) m*B).trace)
      ((((m+1) • wordSum (A+z • B) B n (m+1))*B).trace) z at h
    rw [(h.const_mul (m.factorial:ℂ)).deriv,smul_mul_assoc,trace_smul,nsmul_eq_mul,
      Nat.factorial_succ]
    push_cast
    ring

theorem marked_trace (A B : Mat d) (n m : ℕ) :
    ((m+1:ℕ):ℂ)*(wordSum A B n (m+1)).trace =
      ((n+m+1:ℕ):ℂ)*(wordSum A B n m*B).trace := by
  have h := congrFun (trace_power_derivative A B n (m+1)) 0
  rw [iteratedDeriv_succ',← Nat.add_assoc,marked_derivative,
    iteratedDeriv_const_mul_field,with_final_letter,zero_smul,add_zero,Nat.factorial_succ,
    Nat.cast_mul] at h
  simp only [zero_smul,add_zero] at h
  apply mul_left_cancel₀ (show (m.factorial:ℂ) ≠ 0 by exact_mod_cast m.factorial_ne_zero)
  linear_combination -h

theorem average_marked (A B : Mat d) (n m : ℕ) :
    average A B n (m+1) = (wordSum A B n m*B).trace.re / ((n+m).choose m:ℝ) := by
  have h := congrArg Complex.re (marked_trace A B n m)
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  have hc : ((n+m+1:ℕ):ℝ) * (n+m).choose m =
      ((n+m+1).choose (m+1):ℝ)* (m+1:ℕ) := by exact_mod_cast Nat.add_one_mul_choose_eq (n+m) m
  rw [average,← Nat.add_assoc,div_eq_div_iff
    (by exact_mod_cast (Nat.choose_pos (by omega : m+1 ≤ n+m+1)).ne')
    (by exact_mod_cast (Nat.choose_pos (by omega : m ≤ n+m)).ne')]
  apply mul_left_cancel₀ (show ((m+1:ℕ):ℝ) ≠ 0 by positivity)
  linear_combination ((n+m).choose m:ℝ)*h + (wordSum A B n m*B).trace.re*hc

end FormalChemResearch.RefinedBMV
