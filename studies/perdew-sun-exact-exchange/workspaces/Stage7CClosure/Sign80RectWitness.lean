import Stage7CClosure.Sign80Rect

namespace Stage7C.Sign80.Lobatto
open Lean Elab Term Meta Phase Phase.Vector

elab "matrixAt% " a:num b:num m:num i:num : term => do
  let t := axisT a.getNat b.getNat m.getNat i.getNat
  let p := matrices t
  return mkApp2 (Lean.mkConst ``Matrices.mk) (toExpr p.e) (toExpr p.y)

elab "packedAt% " a:num b:num m:num i:num : term => do
  let t := axisT a.getNat b.getNat m.getNat i.getNat
  let r := Packed.build (rounded (restore t (matrices t)))
  let ty := Lean.mkConst ``Packed.Term
  let box := fun b : Box => mkApp2 (Lean.mkConst ``Signed.Range.mk) (mkIntLit b.lo) (mkIntLit b.hi)
  let encode := fun x : Packed.Term =>
    mkAppN (Lean.mkConst ``Packed.Term.mk) (#[x.p,x.q,x.tail,x.lp,x.ln,x.hp,x.hn].map mkRawNatLit)
  let group := fun xs : List Packed.Term => mkListLit ty (xs.map encode)
  let gs ← mkListLit (mkApp (Lean.mkConst ``List [.zero]) ty) (← r.g.mapM fun xs => do group xs)
  let ex ← mkListLit (Lean.mkConst ``Packed.Extra) (← r.extra.mapM fun e => do
    mkAppM ``Prod.mk #[box e.1, ← mkAppM ``Prod.mk #[box e.2.1,box e.2.2]])
  return mkApp4 (Lean.mkConst ``Packed.Row.mk) (box t) gs (← group r.y) ex

elab "rectNet% " m:num n:num data:num : term => do
  let word := data.getNat
  let width := n.getNat+1
  let xs := (List.range (m.getNat+1)).map fun i => mkRawNatLit <|
    (List.range width).foldr (fun j r => (r <<< 160) + (limb word 64 (width*i+j) <<< 60)) 0
  mkArrayLit (Lean.mkConst ``Nat) xs

end Stage7C.Sign80.Lobatto
