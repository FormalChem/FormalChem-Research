import PackedIdentity

open Lean Elab Term

namespace Phase4A

private def readPackedPoint (text : String) : TermElabM (Nat × Int) := do
  match text.splitOn ":" with
  | [i, c] =>
    match i.toNat?, c.toInt? with
    | some index, some coeff => pure (index, coeff)
    | _, _ => throwError "invalid integer in packed input fixture"
  | _ => throwError "invalid packed input fixture entry"

private partial def packedValue (bits : Nat) (terms : Array (Nat × Int))
    (lo hi : Nat) : Nat × Int :=
  if hi-lo ≤ 1 then terms[lo]!
  else
    let mid := lo + (hi-lo)/2
    let (start,left) := packedValue bits terms lo mid
    let (offset,right) := packedValue bits terms mid hi
    (start,left + shift right (bits*(offset-start)))

private partial def literalTree (bits : Nat) (terms : Array (Nat × Int))
    (lo hi : Nat) : Nat × Expr :=
  let start := terms[lo]!.1
  let last := terms[hi-1]!.1
  if last-start < 4096 then
    let (_,value) := packedValue bits terms lo hi
    (start, toExpr value)
  else
    let mid := lo + (hi-lo)/2
    let (_, left) := literalTree bits terms lo mid
    let (offset, right) := literalTree bits terms mid hi
    let shifted := mkApp2 (mkConst ``Phase4A.shift) right (mkNatLit (bits*(offset-start)))
    (start, mkApp2 (mkConst ``Int.add) left shifted)

elab "packedFixture" bits:num data:str : term => do
  let terms ← (data.getString.splitOn ",").mapM readPackedPoint
  let (offset, expr) := literalTree bits.getNat terms.toArray 0 terms.length
  if offset == 0 then return expr
  return mkApp2 (mkConst ``Phase4A.shift) expr (mkNatLit (bits.getNat*offset))

end Phase4A
