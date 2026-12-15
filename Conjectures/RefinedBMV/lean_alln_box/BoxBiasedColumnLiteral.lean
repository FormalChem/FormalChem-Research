import Lean

namespace RefinedBMV.AllNCubic.Interior
open Lean Elab Term

/-- Materialize the nonnegative word used by the kernel-checked source contraction. -/
elab "boxBiasedColumn" bits:num data:str : term => do
  let width := bits.getNat
  let half : Int := ((1 <<< width : Nat):Int)/2
  let mut z : Int := 0
  if !data.getString.isEmpty then
    for field in (data.getString.splitOn ",").reverse do
      let some v := field.toInt? | throwError "invalid integer coefficient"
      z := v+half+(z <<< width)
  return toExpr z

end RefinedBMV.AllNCubic.Interior
