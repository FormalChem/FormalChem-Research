import Stage8Universal.D512.Core.Chunks
import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.GramLines
import Lean

namespace Stage8Universal.D512
open Lean Core
open Lean Elab Command

macro "momentData " i:num : term => do
  intTerm (wMomentFast 512 1344 3328 64 i.getNat gramLines)

private def intExpr (v : Int) : Expr :=
  if v ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkNatLit v.toNat)
  else mkApp (mkConst ``Int.negSucc) (mkNatLit (v.natAbs - 1))

elab "momentDef " i:num : command => do
  let n := i.getNat
  let val := wMomentFast 512 1344 3328 64 n gramLines
  let nm := (← getCurrNamespace) ++ Name.mkSimple s!"moment{n}"
  let decl := Declaration.defnDecl {
    name := nm
    levelParams := []
    type := mkConst ``Int
    value := intExpr val
    hints := ReducibilityHints.regular 0
    safety := DefinitionSafety.safe }
  liftCoreM (addDecl decl)

end Stage8Universal.D512
