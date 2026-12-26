module

public import FormalChemResearch.PerdewSunFx.WeightsBlock

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Polynomial Axis

theorem shape_degree {i : ℕ} (hi : i ≤ 60) : (Axis.shape i).natDegree < 61 := by
  have a : (1+X : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have b : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  rw [Axis.shape]
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_pow,natDegree_pow]
  exact lt_of_le_of_lt (add_le_add (Nat.mul_le_mul_left i a) (Nat.mul_le_mul_left (60-i) b))
    (by omega)

theorem shape_encoding {i : ℕ} (hi : i ≤ 60) (b : ℤ) :
    (1+b)^i*(1-b)^(60-i) = encode b 61 (signedWeight i) := by
  have h := eval_eq_sum_range' (shape_degree hi) (x:=(b:ℝ))
  simp only [← weight_cast] at h
  conv at h => lhs; rw [Axis.shape,eval_mul,eval_pow,eval_pow,eval_add,eval_sub,eval_one,eval_X]
  unfold encode
  exact_mod_cast h

theorem weight_bound {i : ℕ} (hi : i ≤ 60) (k : ℕ) (hk : k < 61) :
    4*|signedWeight i k| ≤ (2:ℤ)^72 := by
  have he : |signedWeight i k| ≤ (↑(k+1:ℕ):ℤ)*2^60 := by
    apply sum_abs_bound
    intro j _
    simp only [alternating,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hh := mul_le_mul (choose_bound (le_refl i) j)
      (choose_bound (le_refl (60-i)) (k-j)) (abs_nonneg _) (by positivity)
    rwa [← pow_add,Nat.add_sub_of_le hi] at hh
  omega

@[expose] def fastBasis (i k : ℕ) : ℤ :=
  lane (2^72) k ((1+(2:ℤ)^72)^i * (1-(2:ℤ)^72)^(60-i)) *
    k.factorial * (60-k).factorial

theorem fastBasis_eq {i k : ℕ} (hi : i ≤ 60) (hk : k < 61) :
    fastBasis i k = fastWeight i k := by
  rw [fastBasis,shape_encoding hi,lane_encode (by norm_num) (weight_bound hi) hk,fastWeight_eq]
  rfl

end Blocks

end FormalChemResearch.PerdewSunFx.D128
