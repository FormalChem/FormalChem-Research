module

public import FormalChemResearch.ZZUnimodality.Certificates.Rules
public import Lean

public meta import FormalChemResearch.ZZUnimodality.Certificates.Rules
public meta import Lean

public meta section
namespace FormalChemResearch.ZZ.Interval.Search
open FormalChemResearch.ZZ.Enclosure
open Lean

/-- All arithmetic side goals are closed Boolean equalities. The proof is
reflexivity, so an incorrect proposed bound is rejected during conversion. -/
def boolRefl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

def quoteBounds (r : Bounds) : Expr :=
  mkAppN (mkConst ``Bounds.mk) (#[r.nodes,r.pBin,r.chiBin,r.large,
    r.pLo,r.pHi,r.chiLo,r.chiHi,r.fLo,r.hLo].map toExpr)

def nilRows := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Bounds)
def consRow (r rs : Expr) := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Bounds) r rs

structure Envelope where
  cell : Bounds
  term : Expr
  proof : Expr

abbrev Index := Std.HashMap (ℤ × ℤ × ℤ × ℤ) Envelope

private def buildGrid (s : Expr) (rs : List Bounds) : Index := Id.run do
  let mut acc := nilRows
  let mut terms := []
  for r in rs.reverse do
    let x := quoteBounds r
    terms := (r,x,acc)::terms
    acc := consRow x acc
  let mut h := mkApp (mkConst ``inclSelf) s
  let mut m : Index := {}
  for (r,x,xs) in terms do
    let proveRectangle := mkApp4 (mkConst ``inclHead) s x xs h
    m := m.insert (r.nodes,r.large,r.pBin,r.chiBin) ⟨r,x,proveRectangle⟩
    h := mkApp4 (mkConst ``inclTail) s x xs h
  return m

private def join (s : Expr) (v : Bool) (a b : Envelope) : Option Envelope := do
  let l := a.cell
  let r := b.cell
  let t : Bounds := ⟨l.nodes,0,0,l.large,
    if v then max l.pLo r.pLo else l.pLo, if v then min l.pHi r.pHi else r.pHi,
    if v then l.chiLo else max l.chiLo r.chiLo, if v then r.chiHi else min l.chiHi r.chiHi,
    max l.fLo r.fLo, max l.hLo r.hLo⟩
  guard (joins v l r t)
  let e := quoteBounds t
  return ⟨t,e,mkAppN (mkConst ``joinBoxes) #[s,toExpr v,a.term,b.term,e,a.proof,b.proof,boolRefl]⟩

structure Cluster where
  x : Bounds
  row : Expr
  items : Expr
  span : ℤ
  size : ℕ
  deriving Inhabited

inductive SplitTree where
  | tip (info : Cluster)
  | fork (info : Cluster) (left right : SplitTree)
  deriving Inhabited

def SplitTree.data : SplitTree → Cluster
  | .tip a | .fork a _ _ => a

private def hull (rs : List Bounds) : Cluster := Id.run do
  let first := rs.headD default
  let mut r := first
  let mut items := nilRows
  let mut p := r.pLo+r.pHi
  let mut P := p
  let mut x := r.chiLo+r.chiHi
  let mut X := x
  let mut F := r.fLo
  for b in rs.reverse do
    items := consRow (quoteBounds b) items
    r := ⟨if r.nodes = b.nodes then r.nodes else -1,0,0,max b.large r.large,
      min b.pLo r.pLo,max b.pHi r.pHi,min b.chiLo r.chiLo,max b.chiHi r.chiHi,
      min b.fLo r.fLo,min b.hLo r.hLo⟩
    p := min p (b.pLo+b.pHi)
    P := max P (b.pLo+b.pHi)
    x := min x (b.chiLo+b.chiHi)
    X := max X (b.chiLo+b.chiHi)
    F := max F b.fLo
  return ⟨r,quoteBounds r,items,max ((P-p)*20) ((X-x)*10)+(F-r.fLo)*3,rs.length⟩

def clusterTree : ℕ → List Bounds → SplitTree
  | 0, rs => .tip (hull rs)
  | fuel+1, rs =>
    let a := hull rs
    if rs.length ≤ 1 then .tip a else
    let fst := rs.headD default
    let lst := rs.getLast?.getD default
    let m := if fst.nodes ≠ lst.nodes then (rs.takeWhile (·.nodes == fst.nodes)).length
      else if fst.pBin ≠ lst.pBin then
        (rs.takeWhile (·.pBin ≤ (fst.pBin+lst.pBin)/2)).length
      else rs.length/2
    .fork a (clusterTree fuel (rs.take m)) (clusterTree fuel (rs.drop m))

structure Input where
  sl : Sheet
  term : Expr
  idx : Index

def readSheet (n : ℕ) : CoreM Input := do
  let ss := sheets
  let some sl := ss[n]? | throwError "panel out of range"
  let term := mkApp (mkConst ``sheetOf) (mkConst ((`FormalChemResearch.ZZ.Certificate).str s!"panel{n}"))
  return ⟨sl,term,buildGrid term sl.cells⟩

def findRegion (s : Input) (a b : Bounds) (l h : ℤ) (L J d j : ℕ) : Option Envelope := do
  let o := estimate s.sl a b (Fraction.unitOf l) (Fraction.unitOf h) L J d j
  let m := min s.sl.nodeCap (1+(a.nodes+b.nodes))
  let flag : ℤ := if s.sl.tail && decide (0 < L) then 1 else 0
  let bins (p q : Fraction) (k : ℤ) : ℤ × ℕ := Id.run do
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
      guard ((Fraction.unitOf y.cell.fLo).le o.f && (Fraction.unitOf y.cell.hLo).le o.h)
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

def proveRectangle (s : Input) (a b : Cluster) (l h : ℤ) (L J d : ℕ) : Option Expr := do
  let mut hs := #[]
  for j in [:d+1] do
    let y ← findRegion s a.x b.x l h L J d j
    hs := hs.push y
  let mut e := boolRefl
  for i in [:d+1] do
    let j := d-i
    let some v := hs[j]? | failure
    let args := #[s.term,a.row,b.row,v.term,toExpr l,toExpr h,toExpr L,toExpr J,toExpr d]
    e := if i == 0 then mkAppN (mkConst ``last) (args ++ #[v.proof,boolRefl])
      else mkAppN (mkConst ``more) (args ++ #[toExpr j,v.proof,boolRefl,e])
  return mkAppN (mkConst ``box) #[s.term,a.items,b.items,a.row,b.row,
    toExpr l,toExpr h,toExpr L,toExpr J,toExpr d,boolRefl,boolRefl,boolRefl,e]

end FormalChemResearch.ZZ.Interval.Search

namespace FormalChemResearch.ZZ.Interval.Search
open FormalChemResearch.ZZ.Enclosure
open Lean

structure Derivation where
  term : Expr
  leaves : ℕ

private def emit (s : Input) (a b : Cluster) (l h : ℤ) (L J : ℕ) (name : Name)
    (p : Derivation) : CoreM Derivation := do
  let goal := mkAppN (mkConst ``encloses) #[s.term,a.items,b.items,toExpr l,toExpr h,toExpr L,toExpr J]
  addDecl <| .thmDecl { name, levelParams := [], type := goal, value := p.term }
  return ⟨mkConst name,0⟩

private def applyBinary (p q : Derivation) (rule : Name) (args : Array Expr) : Derivation :=
  ⟨mkAppN (mkConst rule) (args ++ #[p.term,q.term]),p.leaves+q.leaves⟩

private def reverse (s : Input) (a b : Cluster) (l h : ℤ) (L J : ℕ) (p : Derivation) : Derivation :=
  ⟨mkAppN (mkConst ``flipBox) #[s.term,a.items,b.items,toExpr l,toExpr h,toExpr L,toExpr J,p.term],p.leaves⟩

private def tryEnclosure (s : Input) (a b : Cluster) (l h : ℤ) (L J : ℕ) : Option Derivation := do
  guard (a.x.nodes ≥ 0 && b.x.nodes ≥ 0)
  for k in (if L == 16 then [1,2,4,8,16,32] else [1]) do
    if let some e := proveRectangle s a b l h L J (k-1) then return ⟨e,k⟩
  failure

private def subdivide (s : Input) (title : Name) (fuel : ℕ) (x y : SplitTree) (same : Bool)
    (l h : ℤ) (L J : ℕ) : CoreM Derivation := do
  match fuel with
  | 0 => throwError "too many subdivisions"
  | n+1 =>
    let a := x.data
    let b := y.data
    if let some p := tryEnclosure s a b l h L J then return p
    let span := a.span+b.span
    let cutT := s.sl.lo == 100000 && h-l > 10000 && span*80000 < 900000*(h-l)
    let cutL := L < J && (span < 3200000 || a.size+b.size == 2)
    let p ← if cutT then do
      let m := (l+h)/2
      let p ← subdivide s (title.str "lo") n x y same l m L J
      let q ← subdivide s (title.str "hi") n x y same m h L J
      pure (applyBinary p q ``bisectT #[s.term,a.items,b.items,toExpr l,toExpr m,toExpr h,toExpr L,toExpr J])
    else if cutL then do
      let m := (L+J)/2
      let p ← subdivide s (title.str "short") n x y same l h L m
      let q ← subdivide s (title.str "long") n x y same l h (m+1) J
      pure (applyBinary p q ``bisectL #[s.term,a.items,b.items,toExpr l,toExpr h,toExpr L,toExpr m,toExpr J])
    else if a.size > 1 && (same || b.size == 1 || a.span ≥ b.span) then do
      let .fork _ u v := x | throwError "incomplete left subdivision"
      let args := #[s.term,u.data.items,v.data.items]
      let params := #[toExpr l,toExpr h,toExpr L,toExpr J]
      if same then
        let ll ← subdivide s (title.str "ll") n u u true l h L J
        let lr ← subdivide s (title.str "lr") n u v false l h L J
        let rr ← subdivide s (title.str "rr") n v v true l h L J
        let rl := reverse s u.data v.data l h L J lr
        let left := applyBinary ll rl ``glue (args ++ #[u.data.items] ++ params)
        let right := applyBinary lr rr ``glue (args ++ #[v.data.items] ++ params)
        pure (applyBinary (reverse s a u.data l h L J left)
            (reverse s a v.data l h L J right) ``glue (args ++ #[a.items] ++ params))
      else
        let p ← subdivide s (title.str "left") n u y false l h L J
        let q ← subdivide s (title.str "right") n v y false l h L J
        pure (applyBinary p q ``glue (args ++ #[b.items] ++ params))
    else if b.size > 1 then do
      let .fork _ u v := y | throwError "incomplete right subdivision"
      let p ← subdivide s (title.str "a") n u x false l h L J
      let q ← subdivide s (title.str "b") n v x false l h L J
      pure (reverse s b a l h L J (applyBinary p q ``glue
        #[s.term,u.data.items,v.data.items,a.items,toExpr l,toExpr h,toExpr L,toExpr J]))
    else if h-l > 5000 then do
      let m := (l+h)/2
      let p ← subdivide s (title.str "l") n x y same l m L J
      let q ← subdivide s (title.str "r") n x y same m h L J
      pure (applyBinary p q ``bisectT #[s.term,a.items,b.items,toExpr l,toExpr m,toExpr h,toExpr L,toExpr J])
    else throwError "no cover at {l}..{h}, lengths {L}..{J}, readSheet {a.x.nodes}/{a.x.pLo}/{a.x.chiLo}, {b.x.nodes}/{b.x.pLo}/{b.x.chiLo}"
    if p.leaves ≥ 1000 then emit s a b l h L J title p else pure p

def proveRange (panel L J : ℕ) : CoreM Unit := do
  let s ← readSheet panel
  let x := clusterTree 50 (vacant::s.sl.cells)
  let name := (`FormalChemResearch.ZZ.Interval).str s!"panel{panel}L{L}R{J}"
  let p ← subdivide s (name.str "part") 100 x x true s.sl.lo s.sl.hi L J
  let full := consRow (mkConst ``vacant) (mkApp (mkConst ``Sheet.cells) s.term)
  let goal := mkAppN (mkConst ``encloses) #[s.term,full,full,
    mkApp (mkConst ``Sheet.lo) s.term,mkApp (mkConst ``Sheet.hi) s.term,toExpr L,toExpr J]
  addDecl <| .thmDecl { name, levelParams := [], type := goal, value := p.term }

end FormalChemResearch.ZZ.Interval.Search
