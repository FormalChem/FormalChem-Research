module

public import FormalChemResearch.EnzymeCRNT.BandData

@[expose] public section
namespace FormalChemResearch.EnzymeCRNT.Certificate
namespace Tree

def distribute (i : Nat) (p q : Tree → Tree) : Tree → Tree
  | num z => node i (p (num z)) (q (num z))
  | node j a b =>
    if j < i then node j (distribute i p q a) (distribute i p q b)
    else if i < j then node i (p (node j a b)) (q (node j a b))
    else node i (p a) (p b + q (node j a b))

def product : Tree → Tree → Tree
  | num z => if z = 0 then fun _ => num 0 else if z = 1 then id else scale z
  | node i a b => distribute i (product a) (product b)

end Tree
open Tree

def envelope :=
  let delta := product c₁ c₂ - c₃
  let loss := product c₁ c₄ - p₅
  product c₄ (product c₃ delta) - product p₅ (product c₂ delta) -
    product loss loss + product multiplier (p₆-num 6*n₆)
