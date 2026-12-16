import Stage7CClosure.AdaptiveWeights

namespace Stage7C.Adaptive
open Dyad
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

def next (s : Bool) (B : Block) (i j : Nat) :=
  Signed.isum (fun l => diff s B i j l * (↑(coeffN (l+1) 0) : Int)) 7

def grouped (i j : Nat) :=
  total (fun a =>
    let b := block blocksE a
    General.lengthBound (next false b i j) (next true b i j) * 2^236) blocksE.length

def near (i : Nat) :=
  total (fun j => mul (mul (grouped i j) (prefactor j)) (div (p j) (p i))) 8

private theorem upper0 : near 0 ≤ 1979981041 * D := by decide +kernel
private theorem upper1 : near 1 ≤ 465727753 * D := by decide +kernel
private theorem upper2 : near 2 ≤ 261876855 * D := by decide +kernel
private theorem upper3 : near 3 ≤ 42501994 * D := by decide +kernel
private theorem upper4 : near 4 ≤ 13671339 * D := by decide +kernel
private theorem upper5 : near 5 ≤ 2163741 * D := by decide +kernel
private theorem upper6 : near 6 ≤ 216954 * D := by decide +kernel
private theorem upper7 : near 7 ≤ 20218 * D := by decide +kernel

private theorem step {i a b : Nat}
    (h : total near i ≤ a) (k : near i ≤ b) : total near (i+1) ≤ a+b := by
  rw [total]
  exact Nat.add_le_add h k

theorem near_ok : total near 8 ≤ 3000000000 * D := by
  have h : total near 0 ≤ 0 := le_rfl
  have h₄ := step (step (step (step h upper0) upper1) upper2) upper3
  have h₈ := step (step (step (step h₄ upper4) upper5) upper6) upper7
  exact h₈.trans (by decide +kernel)

end Stage7C.Adaptive
