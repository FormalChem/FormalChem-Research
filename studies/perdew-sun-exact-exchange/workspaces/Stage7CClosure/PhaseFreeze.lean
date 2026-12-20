import Stage7CClosure.PhaseCompact

namespace Stage7C.Phase.Vector
set_option exponentiation.threshold 1024

def sameBox (x y : Box) := x.lo == y.lo && x.hi == y.hi

def sameG (x y : Gaussian) :=
  sameBox x.rate y.rate && x.degree == y.degree &&
    each (fun i => sameBox (x.coeff i) (y.coeff i)) x.degree

def sameRow (x y : Frame) (i : Nat) :=
  sameG (x.left i) (y.left i) && sameG (x.right i) (y.right i) &&
    each (fun j => sameG (x.both i j) (y.both i j)) 8

def sameY (x y : Frame) :=
  sameBox x.t y.t && each (fun i =>
    sameBox (x.yl i) (y.yl i) && sameBox (x.yr i) (y.yr i) &&
    each (fun j => !confluent (ySep x.t i j) ||
      sameBox (x.exceptional i j) (y.exceptional i j)) 14) 14

def sameFrame (x y : Frame) := sameY x y && each (sameRow x y) 8

def literal {α : Type} (xs : Array α) (d : α) : Table α := ⟨xs,fun _ => d⟩

open Lean Elab Term Meta

private def boxExpr (b : Box) := mkApp2 (Lean.mkConst ``Signed.Range.mk) (mkIntLit b.lo) (mkIntLit b.hi)

private def tableExpr (ty : Expr) (values : List Expr) : TermElabM Expr := do
  let some d := values.head? | throwError "empty coefficient table"
  return mkApp3 (Lean.mkConst ``literal) ty (← mkArrayLit ty values) d

private def gaussExpr (g : Gaussian) : TermElabM Expr := do
  let coeff ← tableExpr (Lean.mkConst ``Signed.Range) (g.coeff.xs.toList.map boxExpr)
  return mkApp3 (Lean.mkConst ``Gaussian.mk) (boxExpr g.rate) (mkRawNatLit g.degree) coeff

/-- The literal is only a witness. Inactive exceptional entries do not enter
the kernel evaluation of screenedValue or the agreement predicate. -/
elab "freeze% " a:num b:num i:num : term => do
  let t := argT a.getNat b.getNat i.getNat
  let r := restore t (matrices t)
  let G := Lean.mkConst ``Gaussian
  let B := Lean.mkConst ``Signed.Range
  let gs := fun (xs : Table Gaussian) => do
    tableExpr G (← xs.xs.toList.mapM gaussExpr)
  let bs := fun (xs : Table Box) => tableExpr B (xs.xs.toList.map boxExpr)
  let both ← tableExpr (mkApp (Lean.mkConst ``Table) G) (← r.both.xs.toList.mapM gs)
  let extra ← tableExpr (mkApp (Lean.mkConst ``Table) B) (← (List.range 14).mapM fun k => do
    tableExpr B ((List.range 14).map fun j => boxExpr
      (if confluent (ySep t k j) then r.exceptional k j else point 0)))
  return mkApp7 (Lean.mkConst ``Frame.mk) (boxExpr t) (← gs r.left) (← gs r.right) both
    (← bs r.yl) (← bs r.yr) extra

end Stage7C.Phase.Vector
