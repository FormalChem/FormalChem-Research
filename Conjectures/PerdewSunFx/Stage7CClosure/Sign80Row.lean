import Stage7CClosure.Sign80Packed
import Stage7CClosure.PhaseCompact

namespace Stage7C.Sign80.Packed
open Phase
set_option exponentiation.threshold 4096

def electric (r : Frame80) (i : Nat) :=
  r.left i :: r.right i :: List.ofFn (fun j : Fin 8 => r.both i j.val)

def single (p v : Box) : Gaussian := ⟨p,1,⟨#[v], fun _ => v⟩⟩

def first (i : Nat) := narrow (screenRate i)
def second (r : Frame80) (j : Nat) := narrow (mul (screenRate j) r.t)
def screen (r : Frame80) :=
  List.ofFn (fun i : Fin 14 => single (first i) (r.yl i)) ++
  List.ofFn (fun i : Fin 14 => single (second r i) (r.yr i))

abbrev Extra := Box × Box × Box

def special (r : Frame80) (i j : Nat) : List Extra :=
  if confluent (ySep r.t i j) then [(first i,second r j,r.exceptional i j)] else []

def extras (r : Frame80) :=
  (List.ofFn fun i : Fin 14 => (List.ofFn fun j : Fin 14 => special r i j).flatten).flatten

def extraBox (u : Box) (e : Extra) :=
  mul80 (mul80 e.2.2 u) (hull (exp80 (mul80 e.1 u)) (exp80 (mul80 e.2.1 u)))

def specialSum (u : Box) (xs : List Extra) :=
  xs.foldr (fun e v => (extraBox u e).add v) (point 0)

structure Row where
  t : Box
  g : List (List Term)
  y : List Term
  extra : List Extra

def build (r : Frame80) : Row :=
  ⟨r.t,List.ofFn (fun i : Fin 8 => (electric r i).map pack), (screen r).map pack, extras r⟩

def termsEq : List Term → List Term → Bool
  | [],[] => true
  | a::as,b::bs => a.p == b.p && a.q == b.q && a.tail == b.tail &&
      a.lp == b.lp && a.ln == b.ln && a.hp == b.hp && a.hn == b.hn && termsEq as bs
  | _,_ => false

def extraEq : List Extra → List Extra → Bool
  | [],[] => true
  | a::as,b::bs => a.1.lo == b.1.lo && a.1.hi == b.1.hi &&
      a.2.1.lo == b.2.1.lo && a.2.1.hi == b.2.1.hi &&
      a.2.2.lo == b.2.2.lo && a.2.2.hi == b.2.2.hi && extraEq as bs
  | _,_ => false

def groupOK (xs : List Gaussian) (ys : List Term) := xs.all fits && termsEq (xs.map pack) ys
def rowOK (r : Frame80) (w : Row) (i : Nat) :=
  groupOK (electric r i) (w.g[i]?.getD [])
def screenOK (r : Frame80) (w : Row) :=
  r.t.lo == w.t.lo && r.t.hi == w.t.hi && w.g.length == 8 &&
  groupOK (screen r) w.y && extraEq (extras r) w.extra

def verified (r : Frame80) (w : Row) := screenOK r w && each (rowOK r w) 8

def combined (w : Row) (U : Box) :=
  let V := mul80 U U
  let g := unpack (applyAll w.g.flatten V.lo.toNat V.hi.toNat)
  let y := unpack (applyAll w.y U.lo.toNat U.hi.toNat)
  (mul80 g U).add (y.add (specialSum U w.extra))

def smooth (w : Row) (U : Box) :=
  let t := narrow w.t
  let a := narrow (point (51222766366769*2^210))
  let o := point unit80
  mul80 (narrow (mul w.t w.t))
    ((mul80 t (o.sub (mul80 (mul80 a (o.add t)) U))).add ((combined w U).scale 2))

def smallArg (U : Box) :=
  Nat.ble U.hi.toNat (2^102) && Nat.ble (mul80 U U).hi.toNat (2^102)

open Lean Elab Term Meta Phase.Vector

private def termExpr (x : Packed.Term) :=
  mkApp7 (Lean.mkConst ``Packed.Term.mk) (mkRawNatLit x.p) (mkRawNatLit x.q) (mkRawNatLit x.tail)
    (mkRawNatLit x.lp) (mkRawNatLit x.ln) (mkRawNatLit x.hp) (mkRawNatLit x.hn)

private def boxExpr (b : Box) := mkApp2 (Lean.mkConst ``Signed.Range.mk) (mkIntLit b.lo) (mkIntLit b.hi)

private def extraExpr (e : Extra) :=
  let b := Lean.mkConst ``Signed.Range
  let p := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) b b
  let pair := Lean.mkConst ``Prod.mk [.zero,.zero]
  mkApp4 pair b p (boxExpr e.1) (mkApp4 pair b b (boxExpr e.2.1) (boxExpr e.2.2))

/-- Only generates data. The matrix agreement and all packed words are
certified separately by the kernel. -/
elab "radial80% " a:num b:num i:num : term => do
  let t := argT a.getNat b.getNat i.getNat
  let r := build (rounded (restore t (matrices t)))
  let ty := Lean.mkConst ``Packed.Term
  let row := fun xs : List Packed.Term => mkListLit ty (xs.map termExpr)
  let gs ← mkListLit (mkApp (Lean.mkConst ``List [.zero]) ty) (← r.g.mapM fun xs => do row xs)
  let ex ← mkListLit (Lean.mkConst ``Extra) (r.extra.map extraExpr)
  return mkApp4 (Lean.mkConst ``Row.mk) (boxExpr t) gs (← row r.y) ex

end Stage7C.Sign80.Packed
