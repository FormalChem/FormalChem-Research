import Mathlib
import Stage8Universal.Core.Gram

namespace Stage8Universal
open Stage8Universal.Core
set_option maxHeartbeats 900000

/-- Balanced digit extraction requires a bound on the discarded suffix as
well as on the selected coefficient. Both endpoints on the right are open. -/
theorem digit_eq {bits k : ℕ} {z v upper : ℤ}
    (lo : v * 2^(bits*k) ≤ z + (2:ℤ)^(bits*k)/2 - upper*2^bits*2^(bits*k))
    (hi : z + (2:ℤ)^(bits*k)/2 - upper*2^bits*2^(bits*k) < (v+1)*2^(bits*k))
    (vl : 0 ≤ v + (2:ℤ)^bits/2) (vu : v + (2:ℤ)^bits/2 < 2^bits) :
    digit bits k z = v := by
  have hp : (0:ℤ) < 2^(bits*k) := by positivity
  have e : (z + (2:ℤ)^(bits*k)/2) / 2^(bits*k) = upper*2^bits+v := by
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul hp]
      linarith
    · rw [Int.le_ediv_iff_mul_le hp]
      linarith
  unfold digit
  dsimp only
  rw [e, add_assoc, Int.mul_add_emod_self_right, Int.emod_eq_of_lt vl vu, add_sub_cancel_right]

theorem matrix_floor (d width wd j : ℕ) (hwd : 0 < wd) (z : ℤ) :
    let a := (digit (2*width) (d+1+j) z:ℝ) * (if j=0 then 1 else 2) /
      ((wd:ℝ)*10^44 * 2^(3*(2*d+2)))
    0 ≤ a - (matrixEntry d width wd j z : ℝ) / 2^56 ∧
    a - (matrixEntry d width wd j z : ℝ) / 2^56 < 1 / 2^56 := by
  let x := digit (2*width) (d+1+j) z * (if j=0 then 1 else 2) * 2^56
  let q := (wd:ℤ)*10^44 * 2^(3*(2*d+2))
  have hq : 0 < q := by unfold q; positivity
  have hc : 0 ≤ (x:ℝ) - (q:ℝ)*((x/q:ℤ):ℝ) ∧ (x:ℝ) - (q:ℝ)*((x/q:ℤ):ℝ) < q := by
    exact_mod_cast (show 0 ≤ x - q*(x/q) ∧ x - q*(x/q) < q by
      rw [← Int.emod_def]; exact ⟨Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq⟩)
  have eq : (digit (2*width) (d+1+j) z:ℝ) * (if j=0 then 1 else 2) /
      ((wd:ℝ)*10^44 * 2^(3*(2*d+2))) = (x:ℝ) / q / 2^56 := by
    unfold x q
    split <;> push_cast <;> ring
  dsimp only
  rw [eq]
  change 0 ≤ (x:ℝ) / q / 2^56 - ((x/q:ℤ):ℝ) / 2^56 ∧ _
  have hr : 0 < (q:ℝ) := by exact_mod_cast hq
  unfold matrixEntry
  change _ ∧ (x:ℝ) / q / 2^56 - ((x/q:ℤ):ℝ) / 2^56 < 1/2^56
  constructor <;> field_simp <;> linarith only [hc.1,hc.2]

end Stage8Universal
