import Mathlib

set_option autoImplicit false

namespace RefinedBMV.AllNCubic

open Polynomial Finset

/-- Low-to-high comparison of corresponding digits. The remaining negative part
must be exhausted. Extra high digits in the positive part are harmless. -/
def digitsDominate (base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, b => b == 0
  | fuel+1, a, b =>
    (b % base ≤ a % base) && digitsDominate base fuel (a / base) (b / base)

private theorem horner_at (p : Polynomial ℕ) (b : ℕ) :
    p.eval b = p.coeff 0 + b * p.divX.eval b := by
  have h := congrArg (Polynomial.eval b) (divX_mul_X_add p)
  simpa [mul_comm, add_comm] using h.symm

private theorem divX_bound (p : Polynomial ℕ) {b : ℕ} (hp : p.eval 1 < b) :
    p.divX.eval 1 < b ∧ p.coeff 0 < b := by
  rw [horner_at p 1, one_mul] at hp
  omega

private theorem digit_mod (p : Polynomial ℕ) {b : ℕ} (hp : p.eval 1 < b) :
    p.eval b % b = p.coeff 0 := by
  rw [horner_at, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (divX_bound p hp).2]

private theorem digit_div (p : Polynomial ℕ) {b : ℕ} (hp : p.eval 1 < b) :
    p.eval b / b = p.divX.eval b := by
  have hb : 0 < b := by omega
  rw [horner_at, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (divX_bound p hp).2, zero_add]

private theorem coeff_zero_of_eval_zero {b : ℕ} (hb : 0 < b) (p : Polynomial ℕ) (hp : p.eval b = 0)
    (i : ℕ) : p.coeff i = 0 := by
  by_cases hi : i < p.natDegree+1
  · rw [eval_eq_sum_range] at hp
    have h := Finset.single_le_sum (f := fun j => p.coeff j * b^j)
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    rw [hp] at h
    exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero h)).resolve_right (pow_ne_zero _ hb.ne')
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- A single packed evaluation certifies every coefficient of an integer difference
represented by two natural polynomials. The evaluations at one prevent all carries. -/
theorem packed_coeff_le (a b : Polynomial ℕ) (base fuel : ℕ) (ha : a.eval 1 < base)
    (hb : b.eval 1 < base) (h : digitsDominate base fuel (a.eval base) (b.eval base) = true) :
    ∀ i, b.coeff i ≤ a.coeff i := by
  induction fuel generalizing a b with
  | zero =>
    simp [digitsDominate] at h
    intro i
    rw [coeff_zero_of_eval_zero (by omega) b h i]
    exact Nat.zero_le _
  | succ k ih =>
    simp only [digitsDominate, Bool.and_eq_true, decide_eq_true_eq,
      digit_mod a ha, digit_mod b hb, digit_div a ha, digit_div b hb] at h
    intro i
    cases i with
    | zero => exact h.1
    | succ i =>
      simpa only [coeff_divX] using ih a.divX b.divX (divX_bound a ha).1 (divX_bound b hb).1 h.2 i

theorem packed_eval_le (a b : Polynomial ℕ) (base fuel : ℕ) (ha : a.eval 1 < base)
    (hb : b.eval 1 < base) (h : digitsDominate base fuel (a.eval base) (b.eval base) = true)
    {v : ℝ} (hv : 0 ≤ v) :
    b.eval₂ (Nat.castRingHom ℝ) v ≤ a.eval₂ (Nat.castRingHom ℝ) v := by
  let d := max a.natDegree b.natDegree + 1
  have h₁ : a.natDegree < d := Nat.lt_succ_of_le (le_max_left ..)
  have h₂ : b.natDegree < d := Nat.lt_succ_of_le (le_max_right ..)
  rw [eval₂_eq_sum_range' _ h₁, eval₂_eq_sum_range' _ h₂]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (packed_coeff_le a b base fuel ha hb h i)) (pow_nonneg hv _)

end RefinedBMV.AllNCubic
