module

public import FormalChemResearch.Morse8GlobalMin.Full.Fixed

@[expose] public section


/-! Each factor column stores signed integers as successive biased 56-bit
digits. Only the decoded vectors enter the quadratic form. An entrywise
enclosure of their Gram is sufficient on a bounded physical box. -/

namespace Morse8
set_option maxHeartbeats 1500000

def gramDigit (w k : ℕ) : ℤ := ((w >>> (56*k)) % 2^56 : ℕ) - (2^55:ℤ)

noncomputable def packedDot (a b : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => packedDot a b k + gramDigit a k * gramDigit b k

theorem unpack_dot (a b n : ℕ) : (packedDot a b n:ℝ) =
    ∑ k ∈ Finset.range n, (gramDigit a k:ℝ) * gramDigit b k := by
  induction n with
  | zero => simp [packedDot]
  | succ n ih => rw [packedDot,Int.cast_add,Int.cast_mul,ih,Finset.sum_range_succ]

variable {ι : Type}

noncomputable def gramApprox (T : Finset ι) (A : ι → ι → ℤ) (w : ι → ℕ) (n : ℕ) :=
  decide (∀ i ∈ T, ∀ j ∈ T, |A i j*unitZ - packedDot (w i) (w j) n| ≤ 500000000000000)

theorem packed_nonneg (T : Finset ι) (w : ι → ℕ) (n : ℕ) (x : ι → ℝ) :
    0 ≤ ∑ i ∈ T, ∑ j ∈ T, (packedDot (w i) (w j) n:ℝ)*x i*x j := by
  simp only [unpack_dot,Finset.sum_mul]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ => ?_
  have h (i j : ι) : (gramDigit (w i) k:ℝ)*gramDigit (w j) k*x i*x j =
      ((gramDigit (w i) k:ℝ)*x i)*((gramDigit (w j) k:ℝ)*x j) := by ring
  simp only [h,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_self_nonneg _

theorem gram_approx_bound {T : Finset ι} {A : ι → ι → ℤ} {w : ι → ℕ} {n : ℕ}
    (h : gramApprox T A w n = true) (hc : T.card ≤ 57)
    (x : ι → ℝ) (hx : ∀ i ∈ T, |x i| ≤ 8) :
    -110000000 ≤ ∑ i ∈ T, ∑ j ∈ T, (A i j:ℝ)*x i*x j := by
  have hl (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∈ T) :
      (packedDot (w i) (w j) n:ℝ)*x i*x j ≤
        1000000000000*((A i j:ℝ)*x i*x j)+32000000000000000 := by
    have he := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true h i hi j hj)
    norm_num [unitZ] at he
    have he' := mul_le_mul (mul_le_mul he (hx i hi) (abs_nonneg _) (by norm_num))
      (hx j hj) (abs_nonneg _) (by norm_num)
    rw [← abs_mul,← abs_mul] at he'
    linarith only [(abs_le.mp he').1]
  have hb := (packed_nonneg T w n x).trans (Finset.sum_le_sum fun i hi =>
    Finset.sum_le_sum fun j hj => hl i hi j hj)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hb
  have ht : (T.card:ℝ) ≤ 57 := by exact_mod_cast hc
  linarith only [hb,pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2]

end Morse8
