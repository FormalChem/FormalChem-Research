import Stage8Universal.D512.Core.Basis

namespace Stage8Universal.D512.Basis
open Lean Core.Contraction
set_option exponentiation.threshold 5000

private def chunks (n : Nat) : Nat → MacroM (TSyntax `term)
  | 0 => return quote n
  | k+1 => do
    let lo := quote (n % 2^3600)
    let hi ← chunks (n >>> 3600) k
    `($lo + ($hi <<< 3600))

def proposedNat (n : Nat) : MacroM (TSyntax `term) := do
  if n < 2^3600 then return quote n
  let z ← chunks n (n.log2 / 3600)
  `((by
    change Literal $z
    dsimp only [Nat.reduceAdd, Nat.reduceShiftLeft]
    exact literalValue : Nat))

private def proposed (rows : List Row) : MacroM (TSyntax `term) := do
  let data ← rows.toArray.mapM fun (x,p) => do
    let v ← proposedNat x
    `(($v,$(quote p)))
  `([$data,*])

macro "givenRadial " i:num : term => proposed (radialRows i.getNat)
macro "givenAngular " i:num : term =>
  proposed (angularRows (i.getNat%97) (decide (97 ≤ i.getNat)))
macro "givenPre " i:num : term =>
  proposed (preRows (i.getNat%97) (decide (97 ≤ i.getNat)))
macro "givenMatrix" : term => proposed matrixRows

end Stage8Universal.D512.Basis
