module

public import FormalChemResearch.PerdewSunFx.NaturalDot

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks

@[expose] def rawDigit (u v : ℕ) :=
  Nat.land (Nat.add (Nat.shiftRight (Nat.add (Nat.shiftRight (Nat.mul u v) 18575) 1) 63)
    2417851639229258349412352) 4835703278458516698824703

@[expose] def wideRow (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y::ys => Nat.add (rawDigit x y) (Nat.shiftLeft (wideRow x ys) 82)

@[expose] def encoded (xs ys : List ℤ) : List ℕ :=
  let vs := ys.map (residue 18576)
  xs.map fun x => wideRow (residue 18576 x) vs

@[expose] def agrees (ys : List ℕ) : List ℤ → List ℕ → Bool
  | [], [] => true
  | x::xs, w::ws => wideRow (residue 18576 x) ys == w && agrees ys xs ws
  | _,_ => false

@[expose] def gridOK (xs ys : List ℤ) := agrees (ys.map (residue 18576)) xs

theorem agrees_iff (ys : List ℕ) (xs : List ℤ) (ws : List ℕ) :
    agrees ys xs ws = true ↔ xs.map (fun x => wideRow (residue 18576 x) ys) = ws := by
  induction xs generalizing ws with
  | nil => cases ws <;> simp [agrees]
  | cons x xs ih => cases ws <;> simp [agrees,ih]

end Blocks

end FormalChemResearch.PerdewSunFx.D128
