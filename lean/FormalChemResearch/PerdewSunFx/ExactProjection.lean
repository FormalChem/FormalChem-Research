module

public import FormalChemResearch.PerdewSunFx.BasisConversion

public import FormalChemResearch.PerdewSunFx.RadialGrid
public import FormalChemResearch.PerdewSunFx.FixedPoint

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis

/-- Use 60! as a common denominator for the change of basis. Each
control point is rounded once, after summing all 61 terms. -/
@[expose] def weightNum (i k : ℕ) : ℤ :=
  signedWeight i k * k.factorial * (60-k).factorial

@[expose] def dotNum (xs : List ℤ) (i : ℕ) : ℤ :=
  ∑ k ∈ range 61, read xs k * weightNum i k

@[expose] def project (xs : List ℤ) (i : ℕ) : ℤ :=
  dotNum xs i / (2^21 * (60:ℕ).factorial : ℤ)

theorem weight_ratio (i k : ℕ) (hk : k ≤ 60) :
    (weightNum i k:ℝ)/(60:ℕ).factorial = (signedWeight i k:ℝ)/(60:ℕ).choose k := by
  have hd : (0:ℝ) < (60:ℕ).factorial := by exact_mod_cast Nat.factorial_pos _
  have hc : (0:ℝ) < (60:ℕ).choose k := by exact_mod_cast Nat.choose_pos hk
  rw [div_eq_div_iff hd.ne' hc.ne',weightNum,← Nat.choose_mul_factorial_mul_factorial hk]
  push_cast
  ring

theorem project_error (xs : List ℤ) (i : ℕ) :
    |(dotNum xs i:ℝ) / (2^79 * (60:ℕ).factorial) - project xs i/(2:ℝ)^58| ≤ 1/2^58 := by
  let d : ℤ := 2^21 * (60:ℕ).factorial
  have hd : (0:ℤ) < d := by unfold d; positivity
  have hm : |dotNum xs i - d * project xs i| ≤ d := by
    change |dotNum xs i - d * (dotNum xs i / d)| ≤ d
    rw [← Int.emod_def,abs_of_nonneg (Int.emod_nonneg _ hd.ne')]
    exact (Int.emod_lt_of_pos _ hd).le
  have he : |(dotNum xs i:ℝ) - (d:ℝ) * (project xs i:ℝ)| ≤ (d:ℝ) := by exact_mod_cast hm
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [show (2:ℝ)^79 * (60:ℕ).factorial = (d:ℝ)*2^58 by unfold d;push_cast;ring,
    div_mul_eq_div_div,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^58)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact he

theorem projection (xs : List ℤ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |val xs (2*x-1)/2^79 - panelValue (project xs) x| ≤ 1/2^58 := by
  let f := fun k i => (signedWeight i k:ℝ) / (60:ℕ).choose k
  let a := fun k => (read xs k:ℝ)/2^79
  have ht : val xs (2*x-1)/2^79 = ∑ k ∈ range 61, a k * blendRow 60 x (f k) := by
    rw [val,sum_div]
    refine sum_congr rfl fun k hk => ?_
    unfold f a
    rw [blended_power x (Nat.le_of_lt_succ (mem_range.mp hk)),div_mul_eq_mul_div]
  rw [ht,swap_blend,panelValue]
  apply blend_stable 60 hx
  intro i _
  have he : (∑ k ∈ range 61, a k * f k i) = (dotNum xs i:ℝ) / (2^79 * (60:ℕ).factorial) := by
    rw [dotNum,Int.cast_sum,sum_div]
    refine sum_congr rfl fun k hk => ?_
    unfold a f
    rw [← weight_ratio i k (Nat.le_of_lt_succ (mem_range.mp hk)),div_mul_div_comm,Int.cast_mul]
  rw [he]
  exact project_error xs i

theorem radial_panels {e : PanelEdge} (he : e ∈ radial)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) {j : ℕ} (hj : j < 130) :
    |Real.cos (2*j*Real.arccos (interpolate e x)) -
      panelValue (project (coefficients e j)) x| ≤ radialError := by
  exact (abs_sub_le _ _ _).trans ((add_le_add (radial_approx he hx hj)
    (projection _ hx)).trans (by unfold radialError;norm_num))

end Axis

end FormalChemResearch.PerdewSunFx.D128
