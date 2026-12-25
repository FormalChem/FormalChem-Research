module

public import FormalChemResearch.PerdewSunFx.Contraction

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Real

@[expose] def weightTotal (f : ℕ → ℕ → ℤ) :=
  ∑ k ∈ range 258, (∑ j ∈ range 130, (f j k).natAbs) * (2*(k+1))

theorem sine_linear {w : ℝ} (hw : 0 ≤ w) (k : ℕ) :
    |harmonic (k+1) w| ≤ 2*(k+1:ℕ)*w := by
  refine Real.abs_sin_le_abs.trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.abs_arctan_le_abs (x:=w)
  rw [abs_of_nonneg hw] at h
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem transform_linear (f : ℕ → ℕ → ℤ) (a : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    transform (fun j k => f j k / (2:ℝ)^56) a w ≤ weightTotal f / 2^56 * w := by
  rw [transform,weightTotal,Nat.cast_sum,sum_div,sum_mul]
  refine sum_le_sum fun k _ => ?_
  have hc : |∑ j ∈ range 130, f j k / (2:ℝ)^56 * cos (2*j*a)| ≤
      (∑ j ∈ range 130, (f j k).natAbs : ℕ) / (2:ℝ)^56 := by
    rw [Nat.cast_sum,sum_div]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^56)]
    simpa using mul_le_of_le_one_right (by positivity : 0 ≤ |(f j k:ℝ)| / 2^56)
      (abs_cos_le_one (2*j*a))
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul hc (sine_linear hw k) (abs_nonneg _) (by positivity)).trans_eq ?_
  push_cast
  ring

theorem small_series (h : weightTotal rounded ≤ 250000*2^56) {r w : ℝ}
    (hr : r ∈ Set.Ico 0 1) (hw : 0 < w) (hs : w ≤ 1/200000) :
    seriesValue r w ≤ 7/5 := by
  have h' : (weightTotal rounded:ℝ) ≤ 250000*2^56 := by exact_mod_cast h
  have he := mul_le_mul (div_le_div_of_nonneg_right h' (by norm_num : (0:ℝ) ≤ 2^56)) hs hw.le
    (by positivity)
  refine (rounded_bound hr w).trans ?_
  linarith only [he,transform_linear rounded (arccos r) hw.le]

end FormalChemResearch.PerdewSunFx.D128
