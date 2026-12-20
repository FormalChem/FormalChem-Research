import Stage7CClosure.AdaptivePacking
import Lean

namespace Stage7C.Adaptive.Packed
open Lean

/-- Expand two compact signed endpoints into four nonnegative radix words.
All four words are checked against the original translated coefficients by valid. -/
macro "coefficients% " z:num : term => do
  let some w := z.raw.isNatLit? | Macro.throwError "expected numeral"
  let mut a := 0
  let mut b := 0
  let mut c := 0
  let mut d := 0
  for i in [:70] do
    let x : Int := ((w >>> (320*i)) % 2^160 : Nat) - (2^159 : Int)
    let y : Int := ((w >>> (320*i+160)) % 2^160 : Nat) - (2^159 : Int)
    a := a <<< 400 ||| (max x y).toNat
    b := b <<< 400 ||| (min x y).toNat
    c := c <<< 400 ||| (-(min x y)).toNat
    d := d <<< 400 ||| (-(max x y)).toNat
  `(Words.mk $(quote a) $(quote b) $(quote c) $(quote d))

end Stage7C.Adaptive.Packed
