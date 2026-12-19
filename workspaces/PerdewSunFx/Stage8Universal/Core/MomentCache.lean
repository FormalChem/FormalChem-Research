import Stage8Universal.Core.GramLinesD128

namespace Stage8Universal.D128
open Lean Core

/- The macro only proposes data. The equations in each block are checked
   against momentPacked, and do not require trusting the expansion. -/
def Literal (_ : Nat) := Nat
def literalValue {n : Nat} : Literal n := n

/-- Smaller literals avoid quadratic parsing of a half-million-bit numeral. -/
private def chunks (n : Nat) : Nat → MacroM (TSyntax `term)
  | 0 => return quote n
  | k+1 => do
    let lo := quote (n % 2^7200)
    let hi ← chunks (n >>> 7200) k
    `($lo + ($hi <<< 7200))

macro "momentData " i:num : term => do
  let val := momentPacked 128 576 1024 gramLines i.getNat
  let n := val.natAbs
  let z ← chunks n (n.log2 / 7200)
  let t ← `((by
    change Literal $z
    dsimp only [Nat.reduceAdd, Nat.reduceShiftLeft]
    exact literalValue : Nat))
  if val < 0 then `(-($t : Int)) else `(($t : Int))

end Stage8Universal.D128
