import AllNCubicCore
namespace RefinedBMV.AllNCubic
open Finset

private theorem raise_monomial (d j : ℕ) (hj : j ≤ d) (x : ℝ) :
    x^j = ∑ k ∈ range (d+1), (if j ≤ k then ((d-j).choose (k-j):ℝ) else 0) * x^k*(1-x)^(d-k) := by
  rw [show d+1 = j+(d-j+1) by omega, sum_range_add]
  have hzero : (∑ k ∈ range j, (if j ≤ k then ((d-j).choose (k-j):ℝ) else 0) * x^k*(1-x)^(d-k)) = 0 := by
    apply sum_eq_zero; intro i hi
    simp [not_le_of_gt (mem_range.mp hi)]
  rw [hzero,zero_add]
  have h := add_pow x (1-x) (d-j)
  rw [show x+(1-x) = 1 by ring, one_pow] at h
  calc
    x^j = x^j*1 := by ring
    _ = _ := by
      conv_lhs => rw [h, mul_sum]
      apply sum_congr rfl
      intro i hi
      simp only [Nat.le_add_right,ite_true,Nat.add_sub_cancel_left,pow_add,
        show d-(j+i) = d-j-i by omega]
      ring

def controlNumerator (d k : ℕ) (a : ℕ → ℝ) := ∑ j ∈ range (d+1),
  a j * (if j ≤ k then ((d-j).choose (k-j):ℝ) else 0)

/-- Exact power-to-Bernstein transform with the positive denominator choose(d,k)
kept outside the rounded inequality. Covers both endpoints. -/
theorem power_to_bernstein (d : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (∑ j ∈ range (d+1), a j*x^j) =
    ∑ k ∈ range (d+1), controlNumerator d k a*x^k*(1-x)^(d-k) := by
  simp only [controlNumerator,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [raise_monomial d j (by simpa using hj) x,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- The integer lower controls may be rounded down. The single error is in
units of the polynomial and covers both truncation and rounding. -/
theorem rounded_jet_pos (d : ℕ) (a : ℕ → ℝ) (lower : ℕ → ℤ) {N ε E y : ℝ}
    (hN : 0 < N) (he : 0 ≤ ε) (he' : ε ≤ 1/N)
    (rounding : ∀ i ∈ range (d+1), (lower i:ℝ)*(d.choose i:ℝ) ≤ controlNumerator d i a)
    (margin : ∀ i ∈ range (d+1), E < lower i)
    (remainder : (∑ j ∈ range (d+1), a j*(N*ε)^j)-E ≤ y) : 0 < y := by
  have hx := mul_nonneg hN.le he
  have hx' : N*ε ≤ 1 := by simpa [mul_comm] using (le_div_iff₀ hN).mp he'
  apply rounded_bernstein_pos hx hx' (fun i => (lower i:ℝ)) margin
  apply le_trans _ remainder
  apply sub_le_sub_right
  rw [power_to_bernstein]
  apply sum_le_sum
  intro i hi
  calc
    (lower i:ℝ)*((d.choose i:ℝ)*(N*ε)^i*(1-N*ε)^(d-i)) =
      ((lower i:ℝ)*(d.choose i:ℝ))*(N*ε)^i*(1-N*ε)^(d-i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rounding i hi)
      (pow_nonneg hx _)) (pow_nonneg (sub_nonneg.mpr hx') _)

end RefinedBMV.AllNCubic
