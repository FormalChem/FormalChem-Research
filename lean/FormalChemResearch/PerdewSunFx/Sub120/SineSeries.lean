module

public import FormalChemResearch.PerdewSunFx.Sub120.Tail

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open Real MeasureTheory Finset
noncomputable section

@[expose] def Si (x : ℝ) := ∫ t in (0:ℝ)..x, sinc t

private def mon (j : ℕ) (x : ℝ) := x^j / j.factorial

private theorem integrate_mon (j : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, mon j t) = mon (j+1) x := by
  unfold mon
  rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
  rw [zero_pow (Nat.succ_ne_zero j),sub_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private def trunc (n r : ℕ) (x : ℝ) :=
  ∑ j ∈ range (n+1), (-1:ℝ)^j * mon (2*j+r) x

private theorem integrate_trunc (n r : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, trunc n r t) = trunc n (r+1) x := by
  unfold trunc
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integrate_mon, Nat.add_assoc]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold mon
    fun_prop

private theorem transport (n : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 < t → 0 ≤ (-1:ℝ)^n * (f t - g t)) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^n * ((∫ t in (0:ℝ)..x, f t) - ∫ t in (0:ℝ)..x, g t) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  simpa using intervalIntegral.integral_mono_on_of_le_Ioo hx
    ((continuous_const (y := (0:ℝ))).intervalIntegrable 0 x)
    ((continuous_const.mul (hf.sub hg)).intervalIntegrable 0 x) (fun t ht => h t ht.1)

private theorem sine_sign (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^n * (trunc n 1 x - sin x) := by
  induction n generalizing x with
  | zero =>
    simpa [trunc,mon] using sin_le hx
  | succ n ih =>
    have c : ∀ t, 0 < t → 0 ≤ (-1:ℝ)^(n+1) * (trunc (n+1) 0 t - cos t) := by
      intro t ht
      have p := transport n (f := trunc n 1) (by unfold trunc mon; fun_prop)
        continuous_sin (fun u hu => ih u hu.le) ht.le
      rw [integrate_trunc,integral_sin,cos_zero] at p
      have e : trunc (n+1) 0 t = 1 - trunc n 2 t := by
        unfold trunc
        rw [sum_range_succ']
        simp only [Nat.add_zero, pow_succ, Nat.mul_add, mul_zero, pow_zero,
          mon, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, mul_neg_one, neg_mul,
          sum_neg_distrib]
        ring
      rw [e,pow_succ]
      linarith only [p]
    have p := transport (n+1) (f := trunc (n+1) 0) (by unfold trunc mon; fun_prop)
      continuous_cos c hx
    rw [integrate_trunc,integral_cos,sin_zero,sub_zero] at p
    exact p

@[expose] def approx (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range (n+1), (-1:ℝ)^j * x^(2*j+1) / (((2*j+1).factorial:ℝ) * (2*j+1))

theorem approximation_sign (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^n * (approx n x - Si x) := by
  let f := fun t : ℝ => ∑ j ∈ range (n+1), (-1:ℝ)^j * t^(2*j) / (2*j+1).factorial
  have s (t : ℝ) (ht : 0 < t) : 0 ≤ (-1:ℝ)^n * (f t - sinc t) := by
    apply nonneg_of_mul_nonneg_left _ ht
    rw [mul_assoc,sub_mul,sinc_of_ne_zero ht.ne',div_mul_cancel₀ _ ht.ne']
    have e : f t * t = trunc n 1 t := by
      unfold f trunc mon
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by rw [pow_succ t]; ring
    rw [e]
    exact sine_sign n t ht.le
  have a := transport n (f := f) (by unfold f; fun_prop) continuous_sinc s hx
  have e : (∫ t in (0:ℝ)..x, f t) = approx n x := by
    unfold f approx
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,
        zero_pow (Nat.succ_ne_zero _),sub_zero]
      push_cast
      simp only [div_eq_mul_inv, mul_inv]
      ring
    · intro i _
      apply Continuous.intervalIntegrable
      fun_prop
  rw [e] at a
  exact a

end
end FormalChemResearch.PerdewSunFx.Sub120
