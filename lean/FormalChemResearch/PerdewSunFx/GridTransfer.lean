module

public import FormalChemResearch.PerdewSunFx.BlockRoot

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Partition

theorem west_eq {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i ≤ n, f i = g i) :
    west n f = west n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [west,west]
    apply ih
    intro i hi
    rw [midpoint,midpoint,h i (by omega),h (i+1) (by omega)]

theorem restrict_eq {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i ≤ n, f i = g i)
    (a : Bool) (k : ℕ) (hk : k ≤ n) : restrictRow n a f k = restrictRow n a g k := by
  unfold restrictRow
  split
  · exact west_eq fun i _ => h _ (Nat.sub_le _ _)
  · exact west_eq fun i hi => h _ (hi.trans hk)

@[expose] def Same (f g : Table) := ∀ i ≤ 62, ∀ j ≤ 61, f i j = g i j

theorem branch_eq {f g : Table} (h : Same f g) (a b : Bool) :
    Same (branchGrid f a b) (branchGrid g a b) := by
  intro i hi j hj
  unfold branchGrid
  split
  · exact restrict_eq (h i hi) b j hj
  · exact restrict_eq (fun k hk => h k hk j hj) b i hi

theorem blend_eq_of_same {f g : Table} (h : Same f g) (x y : ℝ) :
    blendGrid 62 61 f x y = blendGrid 62 61 g x y := by
  unfold blendGrid blendRow
  refine sum_congr rfl fun i hi => congrArg _ (sum_congr rfl fun j hj => ?_)
  dsimp only
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)) j (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem signs_transfer {f g : Table} {inv : Bool} {t : Tree} {b : Box}
    (h : Same f g) (hs : signs inv t b f) : signs inv t b g := by
  induction t generalizing f g b with
  | terminal k =>
    intro hk x hx y hy
    rw [← blend_eq_of_same h]
    exact hs hk x hx y hy
  | split a l r hl hr =>
    exact ⟨hl (branch_eq h a false) hs.1,hr (branch_eq h a true) hs.2⟩

end Blocks

end FormalChemResearch.PerdewSunFx.D128
