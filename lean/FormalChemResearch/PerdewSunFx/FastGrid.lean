module

public import FormalChemResearch.PerdewSunFx.BlockSound

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Lanes

@[expose] def finish (x y : ℤ) : ℤ := readDot 144 130 x y >>> 62

@[expose] def blockGrid (xs ys : List ℤ) (i j : ℕ) :=
  if i < 61 ∧ j < 61 then finish (Axis.read xs i) (Axis.read ys j) else 0

theorem finish_eq {a b : ℕ → ℕ → ℤ} {xs ys : List ℤ}
    (hx : Correct 130 false a xs) (hy : Correct 130 true b ys) {i j : ℕ}
    (hi : i < 61) (hj : j < 61) :
    blockGrid xs ys i j = shiftedDot 130 62 (fun k => a k i) (fun k => b k j) := by
  obtain ⟨ha,he⟩ := hx i hi
  obtain ⟨hb,hf⟩ := hy j hj
  simp only [blockGrid,hi,hj,true_and,↓reduceIte,Axis.read,he,hf,Option.getD_some,
    finish,Bool.false_eq_true]
  rw [readDot_spec,dot_spec (by decide) (by decide) ha hb (by norm_num),
    Int.shiftRight_eq_div_pow,shiftedDot,Nat.cast_pow,Nat.cast_ofNat]

theorem block_eq {p q : Edge} {inv : Bool} {xs ys : List ℤ}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (columns inv q)) ys)
    {i j : ℕ} (hi : i < 61) (hj : j < 61) :
    blockGrid xs ys i j = gridEntry p q inv i j :=
  (finish_eq hx hy hi hj).trans (gridEntry_eq p q inv i j).symm

end Blocks

end FormalChemResearch.PerdewSunFx.D128
