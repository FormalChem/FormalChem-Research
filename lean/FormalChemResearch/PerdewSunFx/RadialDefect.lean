module

public import FormalChemResearch.PerdewSunFx.RadialStability

public import FormalChemResearch.PerdewSunFx.RadialTable

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis
noncomputable section

@[expose] def val (xs : List ℤ) (t : ℝ) :=
  ∑ i ∈ range 61, (read xs i:ℝ) * t^i

theorem val_lag (xs : List ℤ) (t : ℝ) :
    val (0::xs) t = t*val xs t - (read xs 60:ℝ)*t^61 := by
  unfold val
  rw [sum_range_succ' _ 60,sum_range_succ _ 60]
  simp only [read,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
    Int.cast_zero,zero_mul,add_zero,mul_add,mul_sum]
  have he : t * (((xs[60]?.getD 0 : ℤ):ℝ) * t^60) = ((xs[60]?.getD 0 : ℤ):ℝ) * t^61 := by ring
  rw [he,add_sub_cancel_right]
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

private theorem term_error (e : PanelEdge) (x y : List ℤ)
    (hx : x.length = 61) (hy : y.length = 61) (i : ℕ) (hi : i < 61) :
    |(center e * (read y i:ℝ) + radius e * (read (0::y) i:ℝ)) -
      16384*((read (next e 0 x y) i:ℝ)+read x i)| ≤ 16384 := by
  rw [read_next e _ _ _ _ (by omega) (by omega)]
  let z := center e * read y i + radius e * lag 0 y i
  have hm : |z-16384*(z/16384 - read x i + read x i)| ≤ 16384 := by
    rw [abs_le]
    omega
  have he : |(z:ℝ)-16384*((↑(z/16384):ℝ) - read x i + read x i)| ≤ 16384 := by
    exact_mod_cast hm
  simp only [z,Int.cast_add,Int.cast_mul,Int.cast_natCast] at he
  rw [Int.cast_sub]
  exact he

theorem defect (e : PanelEdge) (x y : List ℤ)
    (hx : x.length = 61) (hy : y.length = 61) {r t : ℝ} (ht : |t| ≤ 1)
    (hr : 32768*r = center e + radius e*t) :
    |2*r*val y t - val x t - val (next e 0 x y) t| ≤ cost e y := by
  have he : |center e * val y t + radius e * val (0::y) t -
      16384*(val (next e 0 x y) t + val x t)| ≤ 61*16384 := by
    simp only [val,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b:=∑ _i ∈ range 61, (16384:ℝ))
    · refine sum_le_sum fun i hi => ?_
      simp only [← mul_assoc,← add_mul,← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (by rw [abs_pow];exact pow_le_one₀ (abs_nonneg t) ht)).trans
        (term_error e x y hx hy i (mem_range.mp hi))
    · norm_num
  have hc : 61*16384 + radius e * (read y 60).natAbs ≤ cost e y * 16384 := by
    unfold cost
    omega
  have hc' : 61*16384 + (radius e:ℝ) * |(read y 60:ℝ)| ≤ (cost e y:ℝ) * 16384 := by
    simpa using (show (61:ℝ)*16384 + (radius e:ℝ) * ((read y 60).natAbs:ℝ) ≤
      (cost e y:ℝ) * 16384 by exact_mod_cast hc)
  have h₁ : |(radius e:ℝ) * (read y 60:ℝ) * t^61| ≤ radius e * |(read y 60:ℝ)| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) ht)
  rw [val_lag] at he
  rw [abs_le] at he h₁ ⊢
  constructor <;> linarith only [he,h₁,hc',congrArg (· * val y t) hr]

end
end Axis

end FormalChemResearch.PerdewSunFx.D128
