import Lean

namespace RefinedBMV.AllNCubic.Interior
open Lean Elab Term

/-- Encode a sparse input row as integer literals in bounded-size blocks. -/
private partial def literalBlocks (bits : Nat) (xs : Array (Nat × Int)) (lo hi : Nat) :
    Nat × Expr := Id.run do
  let start := xs[lo]!.1
  if xs[hi-1]!.1-start < 2048 then
    let mut acc : Int := 0
    for idx in [lo:hi] do
      let (j,v) := xs[idx]!
      acc := acc + v * ((1 <<< (bits*(j-start)) : Nat) : Int)
    return (start,toExpr acc)
  let mid := lo+(hi-lo)/2
  let (_,left) := literalBlocks bits xs lo mid
  let (pos,right) := literalBlocks bits xs mid hi
  let factor := toExpr ((1 <<< (bits*(pos-start)) : Nat) : Int)
  return (start,mkApp2 (mkConst ``Int.add) left (mkApp2 (mkConst ``Int.mul) right factor))

elab "boxRowLiteral" bits:num data:str : term => do
  if data.getString.isEmpty then return toExpr (0:Int)
  let mut xs := #[]
  for raw in data.getString.splitOn "," do
    let [idx,v] := raw.splitOn ":" | throwError "invalid packed row entry"
    let some j := idx.toNat? | throwError "invalid lane index"
    let some c := v.toInt? | throwError "invalid lane coefficient"
    xs := xs.push (j,c)
  let (start,e) := literalBlocks bits.getNat xs 0 xs.size
  if start == 0 then return e
  return mkApp2 (mkConst ``Int.mul) e (toExpr ((1 <<< (start*bits.getNat) : Nat) : Int))

def boxModSum (modulus : Int) (n : Nat) (f : Nat → Int) : Int :=
  (List.range n).foldl (fun acc i => (acc+f i) % modulus) 0

def boxRowTriple (modulus : Int) (a h : Array Int) (k : Nat) : Int :=
  let sq (i : Nat) := boxModSum modulus (i+1)
    (fun j => a[j]?.getD 0 * a[i-j]?.getD 0)
  boxModSum modulus (k+1) fun i =>
    let v := h[k-i]?.getD 0
    if v == 0 then 0 else sq i*v

def boxUnsignedBlock (width : Nat) (cs : Array Int) : Int :=
  let base : Int := (1 <<< width : Nat)
  let half := base/2
  cs.foldr (fun c acc => c+half+base*acc) 0

end RefinedBMV.AllNCubic.Interior
