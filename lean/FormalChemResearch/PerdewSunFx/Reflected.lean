module

public import FormalChemResearch.PerdewSunFx.PackedEvaluation

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

noncomputable section

@[expose] def pairPowers (z : ℝ) (j : ℕ) := z^(258+2*j) + z^(258-2*j)

private theorem reflection (z : ℝ) {n i : ℕ} (hn : n < 130) (hi : i ≤ 2*n) :
    pairPowers z (bin n i) =
      z^(258-2*n+2*i) + z^(258-2*n+2*(2*n-i)) := by
  unfold pairPowers bin
  rcases le_total i n with h|h
  · rw [add_comm]
    congr 2 <;> omega
  · congr 2 <;> omega

private theorem doubled (z : ℝ) {n : ℕ} (hn : n < 130) :
    (∑ i ∈ range (2*n+1), ((2*n).choose i:ℝ) * pairPowers z (bin n i)) =
      2 * (z^(258-2*n) * (z^2+1)^(2*n)) := by
  let f := fun i => ((2*n).choose i:ℝ) * z^(258-2*n+2*i)
  have hf : ∑ i ∈ range (2*n+1), f i = z^(258-2*n)*(z^2+1)^(2*n) := by
    rw [add_pow,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [pow_add,pow_mul,one_pow]
    ring
  have rev : (∑ i ∈ range (2*n+1), f (2*n-i)) = ∑ i ∈ range (2*n+1), f i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect f (2*n+1)
  rw [← hf,two_mul (∑ i ∈ range (2*n+1), f i)]
  conv => rhs; arg 2; rw [← rev]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hh : i ≤ 2*n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [reflection z hn hh,mul_add]
  unfold f
  rw [Nat.choose_symm hh]

theorem binomial_pair (z : ℝ) (hz : 0 < z) {n : ℕ} (hn : n < 130) :
    (∑ j ∈ range 130, (cosineInt n j:ℝ)*pairPowers z j) =
      2 * argument z ^ (2*n) * (2*z)^258 := by
  simp only [cosineInt,Int.cast_sum,Int.cast_ite,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_natCast,Int.cast_zero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  have hm (i : ℕ) (hi : i ∈ range (2*n+1)) : bin n i ∈ range 130 :=
    mem_range.mpr ((bin_le hi).trans_lt hn)
  have he : (∑ i ∈ range (2*n+1), ∑ j ∈ range 130,
      if bin n i = j then ((2*n).choose i:ℝ)*2^(258-2*n)*pairPowers z j else 0) =
      (∑ i ∈ range (2*n+1), ((2*n).choose i:ℝ)*pairPowers z (bin n i))*2^(258-2*n) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    simp only [sum_ite_eq,hm i hi,↓reduceIte]
    ring
  rw [he,doubled z hn,argument,div_pow]
  have hs : (2*z)^258 = (2*z)^(2*n) * (2*z)^(258-2*n) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega : 2*n ≤ 258)]
  rw [hs,mul_pow 2 z (258-2*n)]
  field_simp

end

end FormalChemResearch.PerdewSunFx.D128
