import Stage8Universal.Core.Gram

namespace Stage8Universal.D512
open Lean Core

def Literal (_ : Nat) := Nat
def literalValue {n : Nat} : Literal n := n

private def decChunks (n : Nat) : Nat → MacroM (TSyntax `term)
  | 0 => return quote n
  | k+1 => do
    let lo := quote (n % 2^14400)
    let hi ← decChunks (n >>> 14400) k
    `($lo + ($hi <<< 14400))

def natTerm (n : Nat) : MacroM (TSyntax `term) := do
  if n < 2^14400 then return quote n
  let z ← decChunks n (n.log2 / 14400)
  `((by
    change Literal $z
    dsimp only [Nat.reduceAdd, Nat.reduceShiftLeft]
    exact literalValue : Nat))

def intTerm (v : Int) : MacroM (TSyntax `term) := do
  let t ← natTerm v.natAbs
  if v < 0 then `(-($t : Int)) else `(($t : Int))

end Stage8Universal.D512
