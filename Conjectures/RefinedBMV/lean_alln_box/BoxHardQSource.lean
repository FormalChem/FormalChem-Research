import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import BoxInputQ
import BoxKernelData
import BoxHardQRows

namespace RefinedBMV.AllNCubic.Interior
open Finset

private theorem beta_zero_axis (kb k i : ℕ) :
    boxAxisInt 0 kb k 0 0 i = if k=0 ∧ i=0 then (kb.factorial:ℤ) else 0 := by
  cases i with
  | zero =>
    cases k with
    | zero => simp [boxAxisInt,boxStepPower,Nat.fast_choose]
    | succ k => simp [boxAxisInt,boxStepPower,Nat.fast_choose]
  | succ i =>
    by_cases h : i+1 ≤ k
    · simp [boxAxisInt,boxStepPower,h]
    · simp [boxAxisInt,h]

private theorem q_axis_only (lb l j : ℕ) (h : l ≠ j+4) :
    boxAxisInt 0 lb l 4 0 j = 0 := by
  by_cases hle : j+4 ≤ l
  · have hp : l-4-j ≠ 0 := by omega
    simp [boxAxisInt,hle,zero_pow hp]
  · simp [boxAxisInt,hle]

private theorem q_raw (kb lb k l j : ℕ) :
    boxRaw boxInputQ kb lb k l j =
      if k = 0 then (kb.factorial:ℤ)*boxAxisInt 0 lb l 4 0 j else 0 := by
  by_cases hk : k=0
  · simp [boxInputQ,boxRaw,BoxAtom.raw,beta_zero_axis,hk,ite_mul,
      Finset.sum_ite_eq',Nat.zero_lt_succ]
  · simp [boxInputQ,boxRaw,BoxAtom.raw,beta_zero_axis,hk]

theorem box_q_raw_support (kb lb k l j : ℕ) (h : k ≠ 0 ∨ l ≠ j+4) :
    boxRaw boxInputQ kb lb k l j = 0 := by
  rcases h with hk | hl
  · simp [q_raw,hk]
  · by_cases hk : k=0 <;> simp [q_raw,hk,q_axis_only lb l j hl]

theorem box_q_seed_support (kb lb prec k l j : ℕ) (h : k ≠ 0 ∨ l ≠ j+4) :
    boxSeed boxInputQ kb lb prec k l j = 0 := by
  rcases h with hk | hl
  · simp [boxSeed,q_raw,hk]
  · by_cases hk : k=0 <;> simp [boxSeed,q_raw,hk,q_axis_only lb l j hl]

def boxHardQSourceRow : ℤ :=
  (List.range 49).foldl (fun s j => s + boxSeed boxInputQ 18 98 256 0 (j+4) j *
    (((1 <<< (952*(145*(j+4)+j)) : ℕ):ℤ))) 0

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem box_hard_q_source_row :
    boxHardQRows = #[boxHardQSourceRow,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by
  decide +kernel

end RefinedBMV.AllNCubic.Interior
