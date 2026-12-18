import Lean

namespace RefinedBMV.AllNCubic.Interior
open Lean Elab Term

private partial def assemble (bits : Nat) (entries : Array (Nat × Int)) (lo hi : Nat) : Nat × Int := Id.run do
  let start := entries[lo]!.1
  if hi-lo≤32 then
    let mut word : Int := 0
    for i in [lo:hi] do
      let (pos,coeff) := entries[i]!
      word := word+(coeff <<< (bits*(pos-start)))
    return (start,word)
  let mid := lo+(hi-lo)/2
  let (_,left) := assemble bits entries lo mid
  let (rightAt,right) := assemble bits entries mid hi
  return (start,left+(right <<< (bits*(rightAt-start))))

/-- Materialize a signed packed input as an integer literal. -/
elab "boxFlatRow" bits:num data:str : term => do
  if data.getString.isEmpty then return toExpr (0:Int)
  let mut entries := #[]
  let mut previous : Option Nat := none
  for field in data.getString.splitOn "," do
    let [pos,coef] := field.splitOn ":" | throwError "invalid packed row entry"
    let some i := pos.toNat? | throwError "invalid lane index"
    let some v := coef.toInt? | throwError "invalid coefficient"
    if let some last := previous then
      unless last<i do throwError "packed row positions must increase"
    entries := entries.push (i,v)
    previous := some i
  let (start,word) := assemble bits.getNat entries 0 entries.size
  return toExpr (word <<< (bits.getNat*start))

end RefinedBMV.AllNCubic.Interior
