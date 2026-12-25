module

public import FormalChemResearch.PerdewSunFx.Reflected

public import FormalChemResearch.PerdewSunFx.PackedBounds

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

theorem sum_pair (k : ℕ) :
    (∑ j ∈ range 130, (exactNumerator j k:ℝ) * pairPowers zBase j) =
      2 * (aggregate (diagonals lines128) k 255:ℝ) := by
  have hz : (0:ℝ) < zBase := by unfold zBase; positivity
  have hd : (0:ℝ) < denominator := by unfold denominator; positivity
  rw [packed_value,even_expansion]
  simp only [exactNumerator,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  simp only [mul_assoc,← mul_sum]
  rw [binomial_pair _ hz (mem_range.mp hn),← column_cast]
  field_simp

@[expose] def folded (k t : ℕ) :=
  (if 129 ≤ t then exactNumerator (t-129) k else 0) +
  (if t ≤ 129 then exactNumerator (129-t) k else 0)

theorem folded_sum (k : ℕ) :
    encode (zBase^2) 259 (folded k) = 2 * aggregate (diagonals lines128) k 255 := by
  have hp : (∑ t ∈ range 259, (if 129 ≤ t then exactNumerator (t-129) k else 0) *
      (zBase^2)^t) = ∑ j ∈ range 130, exactNumerator j k * zBase^(258+2*j) := by
    simp only [ite_mul,zero_mul,← sum_filter]
    symm
    refine sum_bij' (fun j _ => 129+j) (fun t _ => t-129) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_range,mem_filter]; omega
    · simp only [mem_range,mem_filter]; omega
    · intro j _; omega
    · simp only [mem_range,mem_filter]; omega
    · intro j _
      rw [Nat.add_sub_cancel_left,← pow_mul,show 2*(129+j)=258+2*j by omega]
  have hm : (∑ t ∈ range 259, (if t ≤ 129 then exactNumerator (129-t) k else 0) *
      (zBase^2)^t) = ∑ j ∈ range 130, exactNumerator j k * zBase^(258-2*j) := by
    simp only [ite_mul,zero_mul,← sum_filter]
    symm
    refine sum_bij' (fun j _ => 129-j) (fun t _ => 129-t) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_range,mem_filter]; omega
    · simp only [mem_range,mem_filter]; omega
    · simp only [mem_range]; omega
    · simp only [mem_range,mem_filter]; omega
    · intro j hj
      have := mem_range.mp hj
      rw [show 129-(129-j)=j by omega,← pow_mul,show 2*(129-j)=258-2*j by omega]
  simp only [encode,folded,add_mul,sum_add_distrib,hp,hm]
  have he := sum_pair k
  simp only [pairPowers,mul_add,sum_add_distrib] at he
  exact_mod_cast he

theorem lane_numerator {j : ℕ} (hj : j < 130) (k : ℕ) :
    lane (zBase^2) (129+j) (2 * aggregate (diagonals lines128) k 255) =
      exactNumerator j k * (if j = 0 then 2 else 1) := by
  have hb (t : ℕ) (_ : t < 259) : 4 * |folded k t| ≤ zBase^2 := by
    have h (p : Prop) [Decidable p] (i : ℕ) : |if p then exactNumerator i k else 0| ≤ 2^2150 := by
      split
      · exact exact_bound _ _
      · norm_num
    unfold folded
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (h _ _) (h _ _)))
      (by norm_num : (0:ℤ) ≤ 4)).trans ?_
    unfold zBase
    norm_num
  rw [← folded_sum,lane_encode (by unfold zBase; norm_num : 4 ≤ zBase^2) hb (by omega)]
  by_cases h : j = 0
  · subst j; simp [folded]; ring
  · simp [folded,h,show ¬129+j ≤ 129 by omega]

end FormalChemResearch.PerdewSunFx.D128
