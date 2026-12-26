module

public import FormalChemResearch.PerdewSunFx.BoundaryWord


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

@[expose] def layer (a : Bool) : ℕ → ℕ → ℕ
  | 0,w => w
  | n+1,w => layer a n (average (stride a) w)

@[expose] def sheet (a b : Bool) (w i : ℕ) :=
  move a (if b then i else 0) i (layer a (if b then degree a-i else i) w)

@[expose] def gather (a b : Bool) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sheet a b w n ||| gather a b w n

@[expose] def splitWord (a b : Bool) (w : ℕ) := gather a b w (degree a+1)

theorem gather_eq {a : Bool} {i j : ℕ} (hi : i ≤ degree a) (hj : j ≤ degree (!a))
    (b : Bool) (w n : ℕ) (hn : n ≤ degree a + 1) :
    read64 (gather a b w n) (index a j i) =
      if i < n then read64 (layer a (if b then degree a-i else i) w)
        (index a j (if b then i else 0)) else 0 := by
  induction n with
  | zero => simp [gather,read_form]
  | succ n ih =>
    rw [gather,read_or,sheet,move_at hj hi (by omega),ih (by omega)]
    by_cases h : i = n
    · subst n; simp
    · rw [ite_eq_right h,Nat.zero_or]
      split_ifs <;> first | rfl | omega

theorem layer_bound {w : ℕ} (h : Bounded w) (a : Bool) (k : ℕ) : Bounded (layer a k w) := by
  induction k generalizing w with
  | zero => exact h
  | succ k ih => exact ih (average_bound _ _)

theorem index_lt {a : Bool} {i j : ℕ} (hi : i ≤ degree a) (hj : j ≤ degree (!a)) :
    index a j i < 3906 := by
  cases a <;> simp [index,degree] at * <;> omega

theorem split_bound {w : ℕ} (h : Bounded w) (a b : Bool) : Bounded (splitWord a b w) := by
  have aux (i j : ℕ) (hi : i ≤ degree a) (hj : j ≤ degree (!a)) :
      read64 (splitWord a b w) (index a j i) < 2^63 := by
    rw [splitWord,gather_eq hi hj b w _ le_rfl,ite_eq_left (by omega)]
    exact prefix_bound (layer_bound h _ _) (index_lt (by split <;> omega) hj)
  intro i hi j hj
  cases a
  · exact aux i j hi hj
  · exact aux j i hj hi

end Replay

end FormalChemResearch.PerdewSunFx.D128
