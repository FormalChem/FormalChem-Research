import BoxSyntax

namespace RefinedBMV.AllNCubic.Interior
open BoxExpr

structure BoxMonomial where
  betaRate : ℚ := 0
  betaSlope : ℚ := 0
  qRate : ℚ := 0
  qSlope : ℚ := 0
  eps : ℕ := 0
  betaGap : ℕ := 0
  qGap : ℕ := 0
  deriving DecidableEq, Repr, Inhabited

def BoxMonomial.join (a b : BoxMonomial) : BoxMonomial :=
  ⟨a.betaRate+b.betaRate,a.betaSlope+b.betaSlope,a.qRate+b.qRate,a.qSlope+b.qSlope,
    a.eps+b.eps,a.betaGap+b.betaGap,a.qGap+b.qGap⟩

abbrev BoxTerms := List (BoxMonomial × ℚ)

/-- Exponential rates in thirds, nonnegative step offsets and integer weights. -/
structure BoxAtom where
  betaThirds : ℤ
  qThirds : ℤ
  betaStep : ℕ
  qStep : ℕ
  betaDegree : ℕ
  qDegree : ℕ
  epsDegree : ℕ
  weight : ℤ
  deriving DecidableEq, Inhabited

def BoxAtom.toTerm (a : BoxAtom) : BoxMonomial × ℚ :=
  (⟨a.betaThirds/3,-(a.betaStep:ℚ),a.qThirds/3,-(a.qStep:ℚ),
    a.epsDegree,a.betaDegree,a.qDegree⟩,(a.weight:ℚ))

namespace BoxNorm

def insertCoeff (a : BoxMonomial × ℚ) (s : BoxTerms) : BoxTerms :=
  match s with
  | [] => [a]
  | b :: tail => if a.1 = b.1 then (a.1,a.2+b.2) :: tail else a :: b :: tail

def compareRat (x y : ℚ) :=
  compare (x.num*(y.den:ℤ)) (y.num*(x.den:ℤ))

def before (u v : BoxMonomial) : Bool :=
  ((((((compareRat u.betaRate v.betaRate).then (compareRat u.betaSlope v.betaSlope)).then
    (compareRat u.qRate v.qRate)).then (compareRat u.qSlope v.qSlope)).then
    (compare u.eps v.eps)).then (compare u.betaGap v.betaGap)).then (compare u.qGap v.qGap) != .gt

def mergeTerms : ℕ → BoxTerms → BoxTerms → BoxTerms
  | 0, l, r => l++r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, a::l, b::r =>
    if before a.1 b.1 then a::mergeTerms n l (b::r) else b::mergeTerms n (a::l) r

def sortTerms : ℕ → BoxTerms → BoxTerms
  | 0, s => s
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, a::b::tail =>
    let s := a::b::tail
    let k := s.length/2
    mergeTerms s.length (sortTerms n (s.take k)) (sortTerms n (s.drop k))

def compactTerms (a : BoxTerms) : BoxTerms :=
  ((sortTerms a.length a).foldr insertCoeff []).filter (fun v => v.2 != 0)

def mulTerms (a b : BoxTerms) : BoxTerms :=
  a.flatMap fun u => b.map fun v => (u.1.join v.1,u.2*v.2)

end BoxNorm

open BoxNorm

def boxExprTerms : BoxExpr → BoxTerms
  | .scalar c => [({},c)]
  | .epsilon => [({eps := 1},1)]
  | .betaGap => [({betaGap := 1},1)]
  | .qGap => [({qGap := 1},1)]
  | .expRate b s q t => [({betaRate := b,betaSlope := s,qRate := q,qSlope := t},1)]
  | .add a b => compactTerms (boxExprTerms a ++ boxExprTerms b)
  | .sub a b => compactTerms (boxExprTerms a ++ (boxExprTerms b).map fun v => (v.1,-v.2))
  | .mul a b => compactTerms (mulTerms (boxExprTerms a) (boxExprTerms b))


end RefinedBMV.AllNCubic.Interior
