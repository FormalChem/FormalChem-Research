import Lean

namespace RefinedBMV.AllNCubic.Interior
open Lean Elab Term

private def coefficientArray (s : String) : TermElabM (Array Int) := do
  let mut values : Array Int := #[]
  if !s.isEmpty then
    for field in s.splitOn "," do
      let some value := field.toInt? | throwError "invalid integer coefficient"
      values := values.push value
  return values

elab "boxIntArray" data:str : term => do
  return toExpr (← coefficientArray data.getString)

/-- The packed integer is checked against its digit array by the kernel. -/
elab "boxPackedIntArray" bits:num data:str : term => do
  let values ← coefficientArray data.getString
  let width := bits.getNat
  let half : Int := ((1 <<< width : Nat):Int)/2
  let value := values.foldr (fun v z : Int => v+half+(z <<< width)) 0
  return toExpr (values,value)

end RefinedBMV.AllNCubic.Interior
