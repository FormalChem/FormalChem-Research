import Stage7CClosure.FullGram
import Stage7CClosure.RadialWeights

namespace Stage7C.General
open Dyad Full

def lengthBound (x y : Int) :=
  max x.natAbs y.natAbs + up (5 * min x.natAbs y.natAbs) 12

/-- Contact plus all left order-zero coefficients, before taking norms. -/
def projected (b : Block) (j : Nat) :=
  lengthBound (leftE false b j) (leftE true b j) * 2^248

def leadingN (j l : Nat) :=
  mul (mul (total (fun b => projected (block blocksE b) (here j l)) blocksE.length)
    (lagCap l)) (prefactor j)

def errorN (high : Bool) (i k j l : Nat) :=
  let v := mul (radialWeight (here i k) (here j l)) (prefactor j)
  if high then (if 2 ≤ k then v else 0) else (if k = 0 then 8*v else if k = 1 then v else 0)

def weightN (high : Bool) :=
  total (fun i => total (fun k => total (fun j =>
    total (fun l => errorN high i k j l) 7) 8) 7) 8

set_option maxHeartbeats 180000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

theorem low_weight : weightN false ≤ 400000000 * D := by decide +kernel
theorem high_weight : weightN true ≤ 24000000000 * D := by decide +kernel

private theorem lead0 : total (leadingN 0) 7 ≤ 3 * D := by decide +kernel
private theorem lead1 : total (leadingN 1) 7 ≤ 15 * D := by decide +kernel
private theorem lead2 : total (leadingN 2) 7 ≤ 31 * D := by decide +kernel
private theorem lead3 : total (leadingN 3) 7 ≤ 237 * D := by decide +kernel
private theorem lead4 : total (leadingN 4) 7 ≤ 1406 * D := by decide +kernel
private theorem lead5 : total (leadingN 5) 7 ≤ 5519 * D := by decide +kernel
private theorem lead6 : total (leadingN 6) 7 ≤ 15924 * D := by decide +kernel
private theorem lead7 : total (leadingN 7) 7 ≤ 30751 * D := by decide +kernel

private theorem add_lead {i a b : Nat}
    (h : total (fun j => total (leadingN j) 7) i ≤ a)
    (k : total (leadingN i) 7 ≤ b) :
    total (fun j => total (leadingN j) 7) (i+1) ≤ a+b := by
  rw [total]
  exact Nat.add_le_add h k

theorem leading_weight : total (fun j => total (leadingN j) 7) 8 ≤ 53900 * D := by
  have h : total (fun j => total (leadingN j) 7) 0 ≤ 0 := le_refl _
  have h₄ := add_lead (add_lead (add_lead (add_lead h lead0) lead1) lead2) lead3
  have h₈ := add_lead (add_lead (add_lead (add_lead h₄ lead4) lead5) lead6) lead7
  exact h₈.trans (by decide +kernel)

end Stage7C.General
