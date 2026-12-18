import Stage7CClosure.Sign80Rect

namespace Stage7C.Sign80.Lobatto
open Phase

/-- The node and the entire row of the collocation matrix are independent
of both physical endpoints. Each entry is checked once per order. -/
structure BasisRow where
  angle : Box
  weights : Table (Nat × Nat)

def literal {α : Type} (xs : Array α) (fallback : α) : Table α := ⟨xs,fun _ => fallback⟩

open Lean Elab Term Meta in
elab "basis80% " deg:num : term => do
  let m := deg.getNat
  let ty := Lean.mkConst ``BasisRow
  let pair := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
  let rows ← (List.range (m+1)).mapM fun i => do
    let v := unitNode m i
    let angle := mkApp2 (Lean.mkConst ``Signed.Range.mk) (mkIntLit v.lo) (mkIntLit v.hi)
    let entries := (List.range (m+1)).map fun j => toExpr (basis m i j)
    let weights := mkApp3 (Lean.mkConst ``literal) pair (← mkArrayLit pair entries) (toExpr (0,0))
    return mkApp2 (Lean.mkConst ``BasisRow.mk) angle weights
  let some first := rows.head? | throwError "missing collocation weights"
  return mkApp3 (Lean.mkConst ``literal) ty (← mkArrayLit ty rows) first

end Stage7C.Sign80.Lobatto
