module

public import FormalChemResearch.PerdewSunFx.GramPacking

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

private theorem bound_mul {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem moment_bound {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    |momentMatrix factors i j| ≤ 2^820 := by
  rw [← recover_moment hi hj,readMoment]
  have h : |lane windowBase (j+3) (lines128[i]?.getD 0)| ≤ 2^534 := by
    have hl : i < (List.range 128).length := by simpa
    have hb (l : ℕ) : |rawMoment factors (i+3) l| ≤ 2^534 := by
      refine (raw_bound factors (List.Subset.refl _) _ _).trans ?_
      rw [factor_shape.1]
      norm_num
    simp only [lines128,List.getElem?_map,List.getElem?_eq_getElem hl,
      List.getElem_range,Option.map_some,Option.getD_some,gram_encoding factors (List.Subset.refl _)
        (show i+3 < 131 by omega)]
    rw [lane_encode (by unfold windowBase; norm_num : 4 ≤ windowBase)
      (fun l _ => (mul_le_mul_of_nonneg_left (hb l) (by norm_num : (0:ℤ) ≤ 4)).trans
      (by unfold windowBase; norm_num)) (show j+3 < 131 by omega)]
    exact hb _
  have ht : momentScale i j ≤ 2^254 * 257 * 257 * 257 := by
    unfold momentScale
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))) (by omega))
      (by omega)) (by omega)
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg (Nat.cast_nonneg (α:=ℤ) (momentScale i j))]
  have ht' : (momentScale i j:ℤ) ≤ 2^254 * 257 * 257 * 257 := by exact_mod_cast ht
  exact (mul_le_mul h ht' (by positivity) (by positivity)).trans (by norm_num)

theorem convolution_bound {i j t : ℕ} (hi : i < 128) (hj : j < 128) (ht : t ≤ 258) :
    |convolution i j t| ≤ 2^267 := by
  refine (sum_abs_bound (a:=2^129*2^129) ?_).trans ?_
  · intro l _
    apply bound_mul (choose_bound (by omega : i+2 ≤ 129) l)
    simp only [alternating,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact choose_bound (by omega) _
  · exact (mul_le_mul_of_nonneg_right (show ((t+1:ℕ):ℤ) ≤ 259 by omega)
      (by positivity)).trans (by norm_num)

theorem column_bound (k t : ℕ) (ht : t ≤ 258) : |column k t| ≤ 2^1617 := by
  refine (sum_abs_bound (a:=128*(2^820*2^258*2^258*2^267)) ?_).trans (by norm_num)
  intro i hi
  apply sum_abs_bound
  intro j hj
  refine bound_mul (bound_mul (bound_mul (moment_bound hi hj)
    (choose_bound (by omega) _)) ?_) (convolution_bound hi hj ht)
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem numerator_bound {j n : ℕ} (hn : n < 130) :
    |cosineInt n j| ≤ 2^525 := by
  refine (sum_abs_bound (a:=2^258*2^258) ?_).trans ?_
  · intro i _
    split
    · apply bound_mul (choose_bound (by omega) _)
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · norm_num
  · exact (mul_le_mul_of_nonneg_right (show ((2*n+1:ℕ):ℤ) ≤ 259 by omega)
      (by positivity)).trans (by norm_num)

theorem exact_bound (j k : ℕ) : |exactNumerator j k| ≤ 2^2150 := by
  refine (sum_abs_bound (a:=2^1617*2^525) ?_).trans (by norm_num)
  intro n hn
  exact bound_mul (column_bound k (2*n) (by omega)) (numerator_bound hn)

end FormalChemResearch.PerdewSunFx.D128
