module

public import FormalChemResearch.RefinedBMV.Words

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ}

def traceMap (d : ℕ) : Mat d →L[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap

theorem word_derivative (A B : Mat d) (n m : ℕ) (z : ℂ) :
    HasDerivAt (fun t : ℂ => wordSum (A+t • B) B (n+1) m)
      ((m+1) • wordSum (A+z • B) B n (m+1)) z := by
  have h : HasDerivAt (fun t : ℂ => A+t • B) B z := by
    simpa using ((hasDerivAt_id' z).smul_const B).const_add A
  induction n generalizing m with
  | zero =>
    induction m with
    | zero => simpa [wordSum] using h
    | succ m ih =>
      have e := (h.mul_const (B^(m+1))).add (ih.const_mul B)
      simp only [wordSum.eq_1, mul_smul_comm,← pow_succ' B (m+1),Pi.add_def] at e
      simpa only [wordSum.eq_3,wordSum.eq_1,pow_succ' B (m+1),succ_nsmul,add_comm (G := Mat d)] using e
  | succ n ih =>
    induction m with
    | zero =>
      have e := h.mul (ih 0)
      simp only [wordSum.eq_2,Nat.zero_add,one_smul,Pi.mul_def] at e
      simpa only [wordSum.eq_2,wordSum.eq_3,Nat.zero_add,one_smul,pow_succ' _ (n+1),add_comm (G := Mat d)] using e
    | succ m jh =>
      have e := (h.mul (ih (m+1))).add (jh.const_mul B)
      simp only [Pi.add_def,Pi.mul_def,mul_smul_comm] at e
      simp only [wordSum.eq_3] at *
      convert e using 1
      simp only [smul_add,succ_nsmul]
      abel

theorem trace_power_derivative (A B : Mat d) (n m : ℕ) :
    iteratedDeriv m (fun z : ℂ => ((A+z • B)^(n+m)).trace) =
      fun z => (m.factorial : ℂ) * (wordSum (A+z • B) B n m).trace := by
  induction m generalizing n with
  | zero =>
    ext z
    cases n <;> simp [wordSum]
  | succ m ih =>
    rw [show n+(m+1) = n+1+m by omega,iteratedDeriv_succ,ih (n+1)]
    funext z
    have h := (traceMap d).hasFDerivAt.comp_hasDerivAt z (word_derivative A B n m z)
    change HasDerivAt (fun t : ℂ => (wordSum (A+t • B) B (n+1) m).trace)
      (((m+1) • wordSum (A+z • B) B n (m+1)).trace) z at h
    rw [(h.const_mul (m.factorial:ℂ)).deriv,trace_smul,nsmul_eq_mul,Nat.factorial_succ]
    push_cast
    ring

end
end FormalChemResearch.RefinedBMV
