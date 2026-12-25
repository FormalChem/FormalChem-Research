module

public import FormalChemResearch.PerdewSunFx.IntegerModes

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Polynomial
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

@[expose] def alternating (n k : ℕ) : ℤ :=
  (-1)^n * ((-1)^(n-k) * (n.choose k:ℤ))

theorem alternating_cast (n k : ℕ) :
    (alternating n k:ℝ) = ((1-X:ℝ[X])^n).coeff k := by
  rw [show (1-X : ℝ[X]) = C (-1)*(X+C (-1)) by simp; ring,
    mul_pow,← map_pow,coeff_C_mul,coeff_X_add_C_pow]
  simp only [alternating,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]

@[expose] def convolution (i j t : ℕ) : ℤ :=
  ∑ l ∈ range (t+1), ((i+2).choose l : ℤ) * alternating (j+2) (t-l)

theorem convolution_cast (i j t : ℕ) : (convolution i j t:ℝ) = (tensor i j).coeff t := by
  rw [tensor,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [convolution,Int.cast_sum,Int.cast_mul,Int.cast_natCast,alternating_cast,
    coeff_one_add_X_pow]

@[expose] def column (k t : ℕ) : ℤ :=
  ∑ i ∈ range 128, ∑ j ∈ range 128, cleared i j k (momentMatrix factors i j) *
    convolution i j t

theorem column_cast (k t : ℕ) :
    (column k t:ℝ) / denominator = (angularPoly factors k).coeff t := by
  rw [integer_expansion]
  simp only [finsetSum_coeff,coeff_C_mul,column,Int.cast_sum,Int.cast_mul,convolution_cast,
    sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [div_mul_eq_mul_div]

@[expose] def cosineInt (n j : ℕ) : ℤ :=
  ∑ i ∈ range (2*n+1), if bin n i = j then
    ((2*n).choose i:ℤ) * 2^(258-2*n) else 0

theorem cosineInt_spec {n : ℕ} (hn : n < 130) (j : ℕ) :
    (cosineInt n j:ℝ)/2^258 = cosineWeight n j := by
  rw [cosineInt,Int.cast_sum,sum_div,cosineWeight]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
    rw [show (2:ℝ)^258 = 2^(2*n)*2^(258-2*n) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
    field_simp
  · simp

@[expose] def exactNumerator (j k : ℕ) : ℤ :=
  ∑ n ∈ range 130, column k (2*n) * cosineInt n j

@[expose] def divisor : ℕ := denominator * 2^258

private theorem combine_bins (a : ℕ → ℝ) (b : ℕ → ℤ)
    (h : ∀ t, (b t:ℝ) / denominator = a t) (j : ℕ) :
    (∑ n ∈ range 130, a (2*n) * cosineWeight n j) =
    ((∑ n ∈ range 130, b (2*n) * cosineInt n j : ℤ):ℝ) / divisor := by
  have hd : (divisor:ℝ) = (denominator:ℝ) * 2^258 := by
    exact (Nat.cast_mul denominator (2^258)).trans (congrArg ((denominator:ℝ) * ·)
      ((Nat.cast_pow 2 258).trans (congrArg (· ^ (258:ℕ)) (show ((2:ℕ):ℝ) = 2 from Nat.cast_ofNat))))
  have term (n : ℕ) (hn : n ∈ range 130) :
      a (2*n) * cosineWeight n j = ((b (2*n)*cosineInt n j:ℤ):ℝ) / divisor := by
    rw [← h (2*n),← cosineInt_spec (mem_range.mp hn), Int.cast_mul,div_mul_div_comm,hd]
  exact (sum_congr rfl term).trans ((sum_div ..).symm.trans (by rw [Int.cast_sum]))

theorem entry_fraction (j k : ℕ) :
    entry j k = (exactNumerator j k:ℝ) / divisor :=
  combine_bins (angularPoly factors k).coeff (column k) (column_cast k) j

@[expose] def rounded (j k : ℕ) : ℤ := 2^56 * exactNumerator j k / (divisor:ℤ)

theorem roundoff (j k : ℕ) : |2^56 * entry j k - rounded j k| ≤ 1 := by
  have hd : 0 < divisor := by unfold divisor denominator; positivity
  have hn : (0:ℤ) < divisor := by exact_mod_cast hd
  have hp : (0:ℝ) < divisor := by exact_mod_cast hd
  have ha := Int.emod_nonneg (2^56 * exactNumerator j k) hn.ne'
  have hb := Int.emod_lt_of_pos (2^56 * exactNumerator j k) hn
  rw [Int.emod_def] at ha hb
  have he : (0:ℝ) ≤ 2^56 * exactNumerator j k - divisor * (rounded j k:ℝ) := by
    unfold rounded
    exact_mod_cast ha
  have hf : (2:ℝ)^56 * exactNumerator j k - divisor * (rounded j k:ℝ) < divisor := by
    unfold rounded
    exact_mod_cast hb
  rw [entry_fraction,← mul_div_assoc,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith only [he,hp]
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith only [hf]

theorem rounded_bound {r : ℝ} (hr : r ∈ Set.Ico 0 1) (w : ℝ) :
    seriesValue r w ≤ transform (fun j k => rounded j k / (2:ℝ)^56) (Real.arccos r) w +
      33540 / 2^56 :=
  rounded_upper rounded hr w fun j _ k _ => roundoff j k

end FormalChemResearch.PerdewSunFx.D128
