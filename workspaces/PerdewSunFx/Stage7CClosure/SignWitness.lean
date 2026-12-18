import Stage7CClosure.AdaptiveExecute
import Lean

namespace Stage7C.Sign
open Signed Factored Adaptive Lean Elab Term Meta
set_option exponentiation.threshold 1024

/-- Generate concrete integer arguments for the existing kernel checks.
Neither the generator nor its arithmetic occurs in a soundness premise. -/
private def radial (c d code : Nat) (side : Bool) :=
  let u := argU c d side
  let jets := (List.range 70).map fun i =>
    if i < 56 then General.basis code u (i/7) (i%7) else yBasis u (i-56)
  let pack := fun (f : Jet → Signed.Range) =>
    let limb := fun (g : Signed.Range → Int) =>
      jets.foldr (fun x a => (a <<< 160) + (g (f x) + 2^159).toNat) 0
    (limb Signed.Range.lo,limb Signed.Range.hi)
  (pack Jet.base,pack Jet.slope)

elab "signBasis% " c:num d:num code:num side:num axis:num : term => do
  let (p,q) := radial c.getNat d.getNat code.getNat (side.getNat != 0)
  return toExpr (if axis.getNat == 0 then p else q)

def columnsExpr (w : Table) (code : Nat) : MetaM Expr :=
  mkListLit (Lean.mkConst ``Packed.Words) (w.rows.map fun row =>
    let z := Packed.make Packed.right (Packed.coord code row)
    mkApp4 (Lean.mkConst ``Packed.Words.mk) (mkRawNatLit z.a) (mkRawNatLit z.b)
      (mkRawNatLit z.c) (mkRawNatLit z.d))

private def getLimb (e : Expr) : MetaM Nat := do
  let some n ← getNatValue? (← whnf e) | throwError "expected an integer witness"
  return n

def valuesExpr (w : Table) (basis : Expr) : MetaM Expr := do
  let code ← getLimb (.proj ``Adaptive.Basis 2 basis)
  let coeffAt := fun (i : Nat) => do
    let v := Expr.proj ``Adaptive.Basis i basis
    return (← getLimb (.proj ``Prod 0 v), ← getLimb (.proj ``Prod 1 v))
  let a ← coeffAt 4
  let b ← coeffAt 5
  let p := Packed.make Packed.left (load a)
  let q := Packed.make Packed.left (load b)
  let range := Lean.mkConst ``Signed.Range
  let pair := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) range range
  let emit := fun x : Signed.Range =>
    mkApp2 (Lean.mkConst ``Signed.Range.mk) (mkIntLit x.lo) (mkIntLit x.hi)
  mkListLit pair (w.rows.zipIdx.map fun (row,j) =>
    let z := Packed.make Packed.right (Packed.coord code row)
    let term := fun v => emit ((Packed.dot v z).scale (64^j))
    mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) range range (term p) (term q))

end Stage7C.Sign
