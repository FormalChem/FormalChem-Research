import Stage7CClosure.AdaptiveEval

namespace Stage7C.Adaptive
open Dyad General Full

/-- Group left orders zero and one before taking the amplitude.
Their first variation is proportional to this difference. -/
def diff (s : Bool) (b : Block) (i j l : Nat) :=
  Full.gram s b (here i 1) (here j l) - Full.gram s b (here i 0) (here j l)

def diffN (i j l : Nat) :=
  total (fun a =>
    let b := block blocksE a
    lengthBound (diff false b i j l) (diff true b i j l) * 2^248) blocksE.length

def linearN (i j l : Nat) :=
  mul (mul (mul (diffN i j l) (lagCap (l+1))) (prefactor j)) (div (p j) (p i))

def quadraticN (i k j l : Nat) :=
  let v := mul (mul (radialWeight (here i k) (here j l)) (prefactor j)) (sq (div (p j) (p i)))
  if k = 0 then 64*v else if k = 1 then 0 else if k = 2 then v else up v 1000

def lin (i : Nat) := total (fun j => total (linearN i j) 7) 8
def quad (i : Nat) := total (fun k => total (fun j => total (quadraticN i k j) 7) 8) 7

set_option maxHeartbeats 180000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

theorem quadratic_ok : total quad 8 ≤ 180000000000000000 * D := by decide +kernel

end Stage7C.Adaptive
