module

public import FormalChemResearch.PerdewSunFx.FastGrid

public import FormalChemResearch.PerdewSunFx.ResidualTree

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Partition

theorem lift_eq {n : ℕ} {f g : ℕ → ℤ} (h : ∀ k ≤ n, f k = g k)
    (a b : ℤ) (k : ℕ) (hk : k ≤ n+1) : liftInt n a b f k = liftInt n a b g k := by
  rw [liftInt,liftInt,h (k-1) (by omega)]
  by_cases hl : k ≤ n
  · rw [h k hl]
  · rw [show n+1-k = 0 by omega]
    simp

theorem residual_eq {p q : Edge} {inv : Bool} {xs ys : List ℤ}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (columns inv q)) ys)
    (i : ℕ) (hi : i ≤ 62) (j : ℕ) (hj : j ≤ 61) :
    baseGrid p q inv (blockGrid xs ys) i j = baseGrid p q inv (gridEntry p q inv) i j := by
  have he : ∀ k ≤ 60, centered p (blockGrid xs ys) i k =
      centered p (gridEntry p q inv) i k := by
    intro k hk
    exact lift_eq (fun l hl => lift_eq (fun m hm => congrArg
      (fun z : ℤ => -(2^44+220+z)) (block_eq hx hy (by omega : m < 61)
        (by omega : k < 61))) _ _ l hl) _ _ i hi
  rw [baseGrid,baseGrid,multiplyAxis,multiplyAxis, lift_eq he _ _ j hj]
  rfl

theorem entry_transfer {p q : Edge} {inv : Bool} {xs ys : List ℤ}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (columns inv q)) ys) {m : ℤ}
    (ok : entryCheck (baseGrid p q inv (blockGrid xs ys)) m = true) :
    entryCheck (baseGrid p q inv (gridEntry p q inv)) m = true := by
  refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => ?_
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  rw [residual_eq hx hy i (Nat.le_of_lt_succ (List.mem_range.mp hi))
    j (Nat.le_of_lt_succ (List.mem_range.mp hj))] at h
  exact h

end Blocks

end FormalChemResearch.PerdewSunFx.D128
