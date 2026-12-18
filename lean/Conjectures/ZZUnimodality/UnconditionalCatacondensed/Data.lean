import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Decoder
import Lean

namespace ZZCatacondensedUnimod.Decode
open Lean Elab Command

-- The elaborator supplies candidate literals only. Every equality to the
-- original string and its decoded values is checked by kernel conversion.

private def listTerm (t : Expr) (xs : List Expr) : Expr :=
  let cons := mkApp (mkConst ``List.cons [.zero]) t
  xs.reverse.foldl (fun acc x => mkApp2 cons x acc) (mkApp (mkConst ``List.nil [.zero]) t)

private def chars (s : String) : Expr :=
  let values := Array.ofFn (n:=128) fun i => toExpr (Char.ofNat i)
  listTerm (mkConst ``Char) (s.toList.map (fun c => values[c.toNat]!))

private def rowTerm (r : EnclosureRow) : Expr :=
  mkAppN (mkConst ``EnclosureRow.mk) (#[r.nodes,r.pBin,r.chiBin,r.large,
    r.pLo,r.pHi,r.chiLo,r.chiHi,r.fLo,r.hLo].map toExpr)

private def slabTerm (b : Slab) : Expr :=
  let args := #[b.lo,b.hi,b.a,b.nodeCap,b.pBins,b.chiBins].map toExpr
  let rows := listTerm (mkConst ``EnclosureRow) (b.cells.map rowTerm)
  mkApp (mkAppN (mkApp (mkConst ``Slab.mk) (toExpr b.tail)) args) rows

private def checkedDef (n : Name) (t v : Expr) : CoreM Unit :=
  addDecl <| .defnDecl {
    name := n, levelParams := [], type := t, value := v,
    hints := .regular 1, safety := .safe }


set_option maxRecDepth 2000000
set_option maxHeartbeats 300000000

run_cmd liftCoreM do
  let clean := String.ofList (enclosureData.toList.filter (!·.isWhitespace))
  let rest := (clean.drop 2).copy
  let body := (rest.dropEnd 2).copy
  let pieces := body.splitOn "},{"
  checkedDef `ZZCatacondensedUnimod.Decode.original (mkConst ``Text) (chars enclosureData)
  checkedDef `ZZCatacondensedUnimod.Decode.cleaned (mkConst ``Text) (chars clean)
  checkedDef `ZZCatacondensedUnimod.Decode.remainder (mkConst ``Text) (chars rest)
  checkedDef `ZZCatacondensedUnimod.Decode.interior (mkConst ``Text) (chars body)
  for s in pieces, i in [:pieces.length] do
    let some b := slab s.toList | throwError "invalid enclosure data"
    let ns := `ZZCatacondensedUnimod.Decode
    checkedDef (ns.str s!"piece{i}") (mkConst ``Text) (chars s)
    checkedDef (ns.str s!"panel{i}") (mkConst ``Slab) (slabTerm b)

end ZZCatacondensedUnimod.Decode
