module

public import FormalChemResearch.PerdewSunFx.SignedLanes

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

@[expose] def windowBase : ℤ := 2^576

@[expose] def shiftedMode (r : Row) (i : ℕ) :=
  ∑ j ∈ range 128, r.coefficients[j]?.getD 0 * ((j+3).choose i:ℤ)

theorem shiftedMode_eq (r : Row) (i : ℕ) :
    integerMode r i = shiftedMode r (i+3) * (-1)^i := by
  rw [integerMode,shiftedMode,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    rw [Nat.choose_symm_of_eq_add (show j+3 = (j-i)+(i+3) by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega : j+3 < i+3)]
    simp

theorem row_bounds {r : Row} (hr : r ∈ factors) :
    r.weight ≤ 2^107 ∧ r.coefficients.length = 128 ∧
    ∀ j < 128, |r.coefficients[j]?.getD 0| ≤ 2^73 := by
  have h := List.all_eq_true.mp factor_shape.2 r hr
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  refine ⟨h.1.1.2,h.1.2,fun j hj => ?_⟩
  have hj' : j < r.coefficients.length := by omega
  rw [List.getElem?_eq_getElem hj']
  have ha := h.2 _ (List.getElem_mem hj')
  simpa using (show (r.coefficients[j].natAbs:ℤ) ≤ 2^73 by exact_mod_cast ha)

theorem mode_bound {r : Row} (hr : r ∈ factors) (i : ℕ) : |shiftedMode r i| ≤ 2^210 := by
  refine (sum_abs_bound (a:=2^73*2^130) ?_).trans (by norm_num)
  intro j hj
  rw [abs_mul]
  exact mul_le_mul ((row_bounds hr).2.2 j hj) (choose_bound (by omega : j+3 ≤ 130) i) (abs_nonneg _) (by positivity)

@[expose] def stackWindow (r : Row) : ℕ → ℤ
  | 0 => 0
  | j+1 => stackWindow r j + r.coefficients[j]?.getD 0 * (windowBase+1)^(j+3)

theorem stack_spec (r : Row) (m : ℕ) :
    stackWindow r m = ∑ j ∈ range m, r.coefficients[j]?.getD 0 * (windowBase+1)^(j+3) := by
  induction m with
  | zero => simp [stackWindow]
  | succ n ih => rw [stackWindow,ih,sum_range_succ]

theorem window_encoding (r : Row) : stackWindow r 128 = encode windowBase 131 (shiftedMode r) := by
  rw [stack_spec,encode]
  simp only [shiftedMode,sum_mul]
  rw [sum_comm (s:=range 131)]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [add_pow,mul_sum]
  refine (sum_subset (range_mono (by omega : j+3+1 ≤ 131))
    (f:=fun i => r.coefficients[j]?.getD 0 * (windowBase^i * 1^(j+3-i) * ((j+3).choose i:ℤ))) ?_).trans ?_
  · intro i _ h
    simp only [mem_range] at h
    rw [Nat.choose_eq_zero_of_lt (by omega : j+3 < i)]
    simp
  · exact sum_congr rfl fun i _ => by rw [one_pow]; ring

theorem recover_window {r : Row} (hr : r ∈ factors) {i : ℕ} (hi : i < 131) :
    lane windowBase i (stackWindow r 128) = shiftedMode r i := by
  rw [window_encoding]
  exact lane_encode (by unfold windowBase; norm_num)
    (fun j _ => (mul_le_mul_of_nonneg_left (mode_bound hr j) (by norm_num : (0:ℤ) ≤ 4)).trans
      (by unfold windowBase; norm_num)) hi

end FormalChemResearch.PerdewSunFx.D128
