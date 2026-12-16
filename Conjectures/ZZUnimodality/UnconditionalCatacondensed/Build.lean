import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rules
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Data
import Lean

namespace ZZCatacondensedUnimod.Bounds.Build
open Lean

/-- All arithmetic side goals are closed Boolean equalities. The proof is
reflexivity, so an incorrect proposed bound is rejected during conversion. -/
def yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

def rowExpr (r : EnclosureRow) : Expr :=
  mkAppN (mkConst ``EnclosureRow.mk) (#[r.nodes,r.pBin,r.chiBin,r.large,
    r.pLo,r.pHi,r.chiLo,r.chiHi,r.fLo,r.hLo].map toExpr)

def nilRows := mkApp (mkConst ``List.nil [.zero]) (mkConst ``EnclosureRow)
def consRow (r rs : Expr) := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``EnclosureRow) r rs

structure Target where
  cell : EnclosureRow
  term : Expr
  proof : Expr

abbrev Index := Std.HashMap (ℤ × ℤ × ℤ × ℤ) Target

private def index (s : Expr) (rs : List EnclosureRow) : Index := Id.run do
  let mut acc := nilRows
  let mut terms := []
  for r in rs.reverse do
    let x := rowExpr r
    terms := (r,x,acc)::terms
    acc := consRow x acc
  let mut h := mkApp (mkConst ``inclSelf) s
  let mut m : Index := {}
  for (r,x,xs) in terms do
    let cert := mkApp4 (mkConst ``inclHead) s x xs h
    m := m.insert (r.nodes,r.large,r.pBin,r.chiBin) ⟨r,x,cert⟩
    h := mkApp4 (mkConst ``inclTail) s x xs h
  return m

private def join (s : Expr) (v : Bool) (a b : Target) : Option Target := do
  let l := a.cell
  let r := b.cell
  let t : EnclosureRow := ⟨l.nodes,0,0,l.large,
    if v then max l.pLo r.pLo else l.pLo, if v then min l.pHi r.pHi else r.pHi,
    if v then l.chiLo else max l.chiLo r.chiLo, if v then r.chiHi else min l.chiHi r.chiHi,
    max l.fLo r.fLo, max l.hLo r.hLo⟩
  guard (joins v l r t)
  let e := rowExpr t
  return ⟨t,e,mkAppN (mkConst ``joinBoxes) #[s,toExpr v,a.term,b.term,e,a.proof,b.proof,yes]⟩

structure Source where
  x : EnclosureRow
  row : Expr
  items : Expr
  span : ℤ
  size : ℕ
  deriving Inhabited

inductive Tree where
  | tip (info : Source)
  | fork (info : Source) (left right : Tree)
  deriving Inhabited

def Tree.data : Tree → Source
  | .tip a | .fork a _ _ => a

private def bundle (rs : List EnclosureRow) : Source := Id.run do
  let first := rs.headD default
  let mut r := first
  let mut items := nilRows
  let mut p := r.pLo+r.pHi
  let mut P := p
  let mut x := r.chiLo+r.chiHi
  let mut X := x
  let mut F := r.fLo
  for b in rs.reverse do
    items := consRow (rowExpr b) items
    r := ⟨if r.nodes = b.nodes then r.nodes else -1,0,0,max b.large r.large,
      min b.pLo r.pLo,max b.pHi r.pHi,min b.chiLo r.chiLo,max b.chiHi r.chiHi,
      min b.fLo r.fLo,min b.hLo r.hLo⟩
    p := min p (b.pLo+b.pHi)
    P := max P (b.pLo+b.pHi)
    x := min x (b.chiLo+b.chiHi)
    X := max X (b.chiLo+b.chiHi)
    F := max F b.fLo
  return ⟨r,rowExpr r,items,max ((P-p)*20) ((X-x)*10)+(F-r.fLo)*3,rs.length⟩

def gather : ℕ → List EnclosureRow → Tree
  | 0, rs => .tip (bundle rs)
  | fuel+1, rs =>
    let a := bundle rs
    if rs.length ≤ 1 then .tip a else
    let fst := rs.headD default
    let lst := rs.getLast?.getD default
    let m := if fst.nodes ≠ lst.nodes then (rs.takeWhile (·.nodes == fst.nodes)).length
      else if fst.pBin ≠ lst.pBin then
        (rs.takeWhile (·.pBin ≤ (fst.pBin+lst.pBin)/2)).length
      else rs.length/2
    .fork a (gather fuel (rs.take m)) (gather fuel (rs.drop m))

structure Input where
  sl : Slab
  term : Expr
  idx : Index

def inputs (n : ℕ) : CoreM Input := do
  let some ss := publishedSlabs | throwError "invalid published data"
  let some sl := ss[n]? | throwError "panel out of range"
  let term := mkConst ((`ZZCatacondensedUnimod.Decode).str s!"panel{n}")
  return ⟨sl,term,index term sl.cells⟩

def output (s : Input) (a b : EnclosureRow) (l h : ℤ) (L J d j : ℕ) : Option Target := do
  let o := evaluate s.sl a b (Fr.tick l) (Fr.tick h) L J d j
  let m := min s.sl.nodeCap (1+(a.nodes+b.nodes))
  let flag : ℤ := if s.sl.tail && decide (0 < L) then 1 else 0
  let bins (p q : Fr) (k : ℤ) : ℤ × ℕ := Id.run do
    let u := 100000/k
    let i := p.n*100000 / (p.d*u)
    let z := (q.n*100000-1) / (q.d*u)
    return (i,(z-i).toNat+1)
  let (ip,np) := bins o.pl o.ph s.sl.pBins
  let (ix,nx) := bins o.xl o.xh s.sl.chiBins
  let mut out := none
  for i in [:np] do
    let mut col := none
    for k in [:nx] do
      let y ← s.idx[(m,flag,ip+i,ix+k)]?
      guard ((Fr.tick y.cell.fLo).le o.f && (Fr.tick y.cell.hLo).le o.h)
      match col with
      | none => col := some y
      | some x => col := some (← join s.term true x y)
    let x ← col
    match out with
    | none => out := some x
    | some y => out := some (← join s.term false y x)
  let r ← out
  guard (o.fits r.cell)
  return r

def cert (s : Input) (a b : Source) (l h : ℤ) (L J d : ℕ) : Option Expr := do
  let mut hs := #[]
  for j in [:d+1] do
    let y ← output s a.x b.x l h L J d j
    hs := hs.push y
  let mut e := yes
  for i in [:d+1] do
    let j := d-i
    let some v := hs[j]? | failure
    let args := #[s.term,a.row,b.row,v.term,toExpr l,toExpr h,toExpr L,toExpr J,toExpr d]
    e := if i == 0 then mkAppN (mkConst ``last) (args ++ #[v.proof,yes])
      else mkAppN (mkConst ``more) (args ++ #[toExpr j,v.proof,yes,e])
  return mkAppN (mkConst ``box) #[s.term,a.items,b.items,a.row,b.row,
    toExpr l,toExpr h,toExpr L,toExpr J,toExpr d,yes,yes,yes,e]

end ZZCatacondensedUnimod.Bounds.Build
