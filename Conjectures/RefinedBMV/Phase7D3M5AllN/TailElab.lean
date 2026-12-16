import TailSource
import Lean

namespace RefinedBMV.Phase7H.Newton.Sweep
open Code Lean Elab Term

/-- Untrusted hints for the kernel equality in matchesRow. -/
def chunks (stride : Nat) (n : Nat) (z : Int) : List (Nat × Int) :=
  match n with
  | 0 => []
  | 1 => if z == 0 then [] else [(0,z)]
  | k+2 =>
    if z == 0 then [] else
    let m := (k+2)/2
    let b := 2^(stride*m)
    chunks stride m (z.bmod b) ++
      (chunks stride (k+2-m) (z.bdiv b)).map fun a => (m+a.1, a.2)
termination_by n
decreasing_by all_goals omega

def coeffs : Nat → Int → List Int
  | 0, _ => []
  | k+1, z => if z == 0 then [] else z.bmod radix :: coeffs k (z.bdiv radix)

def hint (q : Chart) (k : RowId) : Table :=
  (chunks 6048000 36 (run radix (Symbolic.row q k)).raw).map fun m =>
    (m.1, (chunks 43200 140 m.2).map fun y =>
      (y.1, (chunks 400 108 y.2).map fun x => (x.1,coeffs 10 x.2)))

elab "sourceTable " q:num k:num : term => do
  let chart ← match q.getNat with
    | 0 => pure Chart.first
    | 1 => pure Chart.second
    | 102 => pure Chart.c102
    | 120 => pure Chart.c120
    | 201 => pure Chart.c201
    | 210 => pure Chart.c210
    | 21 => pure Chart.c021
    | _ => throwError "unknown chart"
  let row ← match k.getNat with
    | 113 => pure RowId.r113
    | 122 => pure RowId.r122
    | 131 => pure RowId.r131
    | 212 => pure RowId.r212
    | 221 => pure RowId.r221
    | 311 => pure RowId.r311
    | _ => throwError "unknown row"
  return toExpr (hint chart row)

end RefinedBMV.Phase7H.Newton.Sweep

namespace RefinedBMV.Phase7H.Newton.Sweep
open Lean Elab Term

private def loadList {α : Type} (f : Expr → α) (e : Expr) : List α := Id.run do
  let mut l := []
  let mut v := e
  for _ in [:256] do
    if !v.isAppOf ``List.cons then break
    l := f v.appFn!.appArg! :: l
    v := v.appArg!
  return l.reverse

private def asNat (e : Expr) := e.appFn!.appArg!.rawNatLit?.getD 0

private def asInt (e : Expr) : Int :=
  if e.isAppOf ``Neg.neg then -(asNat e.appArg! : Int) else asNat e

private def asPair {α : Type} (f : Expr → α) (e : Expr) :=
  (asNat e.appFn!.appArg!, f e.appArg!)

def loadSlice (name : Name) (idx : Nat) : TermElabM Slice := do
  let some e := (← getConstInfo name).value? | throwError "missing table"
  let some p := (loadList id e)[idx]? | throwError "missing slice"
  return loadList (asPair (loadList (asPair (loadList asInt)))) p.appArg!

def makeBands (name : Name) (idx B : Nat) (r : Record) : TermElabM Expr := do
  let s ← loadSlice name idx
  return toExpr (bands B (r.xs.map (rate B)) s)

end RefinedBMV.Phase7H.Newton.Sweep

namespace RefinedBMV.Phase7H.Newton.Sweep
open Lean Elab Term

elab "sliceWords " data:ident : term => do
  let some e := (← getConstInfo (← realizeGlobalConstNoOverload data)).value?
    | throwError "missing table"
  let s := loadList (asPair (loadList (asPair (loadList (asPair (loadList asInt)))))) e
  return toExpr (fragments s)

end RefinedBMV.Phase7H.Newton.Sweep
