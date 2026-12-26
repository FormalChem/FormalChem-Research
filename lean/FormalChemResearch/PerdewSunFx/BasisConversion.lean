module

public import FormalChemResearch.PerdewSunFx.Surface

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis
open Polynomial
noncomputable section

@[expose] def signedWeight (i k : ℕ) :=
  ∑ l ∈ range (k+1), (i.choose l:ℤ) * alternating (60-i) (k-l)

@[expose] def shape (i : ℕ) : ℝ[X] := (1+X)^i * (1-X)^(60-i)

theorem weight_cast (i k : ℕ) : (signedWeight i k:ℝ) = (shape i).coeff k := by
  rw [shape,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [signedWeight,Int.cast_sum,Int.cast_mul,Int.cast_natCast,alternating_cast,
    coeff_one_add_X_pow]

theorem basis_polynomial (x : ℝ) :
    ∑ i ∈ range 61, C (basisWeight 60 x i) * shape i = (1+C (2*x-1)*X)^60 := by
  have e : (1+C (2*x-1)*X : ℝ[X]) = C x * (1+X) + C (1-x) * (1-X) := by
    simp only [map_sub,map_mul,map_ofNat,map_one]
    ring
  rw [e,add_pow]
  refine sum_congr rfl fun i _ => ?_
  simp only [basisWeight,shape,map_mul,map_pow,map_natCast,mul_pow]
  ring

theorem blended_power (x : ℝ) {k : ℕ} (hk : k ≤ 60) :
    blendRow 60 x (fun i => (signedWeight i k:ℝ) / (60:ℕ).choose k) = (2*x-1)^k := by
  have hp : (0:ℝ) < (60:ℕ).choose k := by exact_mod_cast Nat.choose_pos hk
  have he := congrArg (fun p : ℝ[X] => p.coeff k) (basis_polynomial x)
  simp only [finsetSum_coeff,coeff_C_mul,← weight_cast] at he
  rw [blendRow]
  simp_rw [← mul_div_assoc,← sum_div]
  rw [he,div_eq_iff hp.ne',add_comm (1:ℝ[X]),add_pow,finsetSum_coeff,sum_eq_single_of_mem k
    (mem_range.mpr (Nat.lt_succ_of_le hk))]
  · rw [one_pow,mul_one,coeff_mul_natCast,mul_pow,← map_pow,coeff_C_mul_X_pow];simp
  · intro i _ hi
    rw [one_pow,mul_one,coeff_mul_natCast,mul_pow,← map_pow,coeff_C_mul_X_pow]
    simp [Ne.symm hi]

end
end Axis

end FormalChemResearch.PerdewSunFx.D128
