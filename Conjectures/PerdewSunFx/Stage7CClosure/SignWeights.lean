import Stage7CClosure.AdaptiveWeights

namespace Stage7C.Adaptive
open Dyad
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

/-- Twice raising the Laguerre order multiplies the value at zero by
(l + 3/2)(l + 5/2). Integrating the derivative contributes a half.
In the other columns each power after the second costs at most 1/40. -/
def numerator (k l : Nat) := if k = 0 then (2*l+3)*(2*l+5) else if k = 1 then 0 else 1
def denominator (k : Nat) := if k = 0 then 8 else 40^(k-2)

def secondN (i k j l : Nat) :=
  let v := mul (mul (radialWeight (here i k) (here j l)) (prefactor j)) (sq (div (p j) (p i)))
  up (v * numerator k l) (denominator k)

def second (i : Nat) := total (fun k => total (fun j => total (secondN i k j) 7) 8) 7
theorem second_ok : total second 8 ≤ 68000000000000000 * D := by decide +kernel

end Stage7C.Adaptive
