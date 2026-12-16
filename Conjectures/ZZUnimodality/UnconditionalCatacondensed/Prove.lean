import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Build

namespace ZZCatacondensedUnimod.Bounds.Build
open Lean

structure Proof where
  term : Expr
  leaves : ℕ

private def emit (s : Input) (a b : Source) (l h : ℤ) (L J : ℕ) (name : Name)
    (p : Proof) : CoreM Proof := do
  let goal := mkAppN (mkConst ``handles) #[s.term,a.items,b.items,toExpr l,toExpr h,toExpr L,toExpr J]
  addDecl <| .thmDecl { name, levelParams := [], type := goal, value := p.term }
  return ⟨mkConst name,0⟩

private def combine (p q : Proof) (rule : Name) (args : Array Expr) : Proof :=
  ⟨mkAppN (mkConst rule) (args ++ #[p.term,q.term]),p.leaves+q.leaves⟩

private def reverse (s : Input) (a b : Source) (l h : ℤ) (L J : ℕ) (p : Proof) : Proof :=
  ⟨mkAppN (mkConst ``flipBox) #[s.term,a.items,b.items,toExpr l,toExpr h,toExpr L,toExpr J,p.term],p.leaves⟩

private def tryLeaf (s : Input) (a b : Source) (l h : ℤ) (L J : ℕ) : Option Proof := do
  guard (a.x.nodes ≥ 0 && b.x.nodes ≥ 0)
  for k in (if L == 16 then [1,2,4,8,16,32] else [1]) do
    if let some e := cert s a b l h L J (k-1) then return ⟨e,k⟩
  failure

private def build (s : Input) (title : Name) (fuel : ℕ) (x y : Tree) (same : Bool)
    (l h : ℤ) (L J : ℕ) : CoreM Proof := do
  match fuel with
  | 0 => throwError "too many subdivisions"
  | n+1 =>
    let a := x.data
    let b := y.data
    if let some p := tryLeaf s a b l h L J then return p
    let span := a.span+b.span
    let cutT := s.sl.lo == 100000 && h-l > 10000 && span*80000 < 900000*(h-l)
    let cutL := L < J && (span < 3200000 || a.size+b.size == 2)
    let p ← if cutT then do
      let m := (l+h)/2
      let p ← build s (title.str "lo") n x y same l m L J
      let q ← build s (title.str "hi") n x y same m h L J
      pure (combine p q ``bisectT #[s.term,a.items,b.items,toExpr l,toExpr m,toExpr h,toExpr L,toExpr J])
    else if cutL then do
      let m := (L+J)/2
      let p ← build s (title.str "short") n x y same l h L m
      let q ← build s (title.str "long") n x y same l h (m+1) J
      pure (combine p q ``bisectL #[s.term,a.items,b.items,toExpr l,toExpr h,toExpr L,toExpr m,toExpr J])
    else if a.size > 1 && (same || b.size == 1 || a.span ≥ b.span) then do
      let .fork _ u v := x | throwError "incomplete left subdivision"
      let args := #[s.term,u.data.items,v.data.items]
      let params := #[toExpr l,toExpr h,toExpr L,toExpr J]
      if same then
        let ll ← build s (title.str "ll") n u u true l h L J
        let lr ← build s (title.str "lr") n u v false l h L J
        let rr ← build s (title.str "rr") n v v true l h L J
        let rl := reverse s u.data v.data l h L J lr
        let left := combine ll rl ``glue (args ++ #[u.data.items] ++ params)
        let right := combine lr rr ``glue (args ++ #[v.data.items] ++ params)
        pure (combine (reverse s a u.data l h L J left)
            (reverse s a v.data l h L J right) ``glue (args ++ #[a.items] ++ params))
      else
        let p ← build s (title.str "left") n u y false l h L J
        let q ← build s (title.str "right") n v y false l h L J
        pure (combine p q ``glue (args ++ #[b.items] ++ params))
    else if b.size > 1 then do
      let .fork _ u v := y | throwError "incomplete right subdivision"
      let p ← build s (title.str "a") n u x false l h L J
      let q ← build s (title.str "b") n v x false l h L J
      pure (reverse s b a l h L J (combine p q ``glue
        #[s.term,u.data.items,v.data.items,a.items,toExpr l,toExpr h,toExpr L,toExpr J]))
    else if h-l > 5000 then do
      let m := (l+h)/2
      let p ← build s (title.str "l") n x y same l m L J
      let q ← build s (title.str "r") n x y same m h L J
      pure (combine p q ``bisectT #[s.term,a.items,b.items,toExpr l,toExpr m,toExpr h,toExpr L,toExpr J])
    else throwError "no cover at {l}..{h}, lengths {L}..{J}, inputs {a.x.nodes}/{a.x.pLo}/{a.x.chiLo}, {b.x.nodes}/{b.x.pLo}/{b.x.chiLo}"
    if p.leaves ≥ 1000 then emit s a b l h L J title p else pure p

def verify (panel L J : ℕ) : CoreM Unit := do
  let s ← inputs panel
  let x := gather 50 (dummy::s.sl.cells)
  let name := (`ZZCatacondensedUnimod.Bounds).str s!"slab{panel}from{L}to{J}"
  let p ← build s (name.str "part") 100 x x true s.sl.lo s.sl.hi L J
  let full := consRow (mkConst ``dummy) (mkApp (mkConst ``Slab.cells) s.term)
  let goal := mkAppN (mkConst ``handles) #[s.term,full,full,
    mkApp (mkConst ``Slab.lo) s.term,mkApp (mkConst ``Slab.hi) s.term,toExpr L,toExpr J]
  addDecl <| .thmDecl { name, levelParams := [], type := goal, value := p.term }

end ZZCatacondensedUnimod.Bounds.Build
