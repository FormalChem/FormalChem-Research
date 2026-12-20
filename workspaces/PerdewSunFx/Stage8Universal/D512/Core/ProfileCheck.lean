import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512.Candidate
open Stage8Universal.Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 15000000
/-- Radial index first. The packed sign proof uses the bound on the sum
    of absolute coefficients proved in score_form. -/
def width : Nat := 2048
def X : Int := (1:Nat) <<< width
def Y : Int := (1:Nat) <<< (63*width)
def E := 1+X
def F := 1+Y

def line (x j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => Nat.add (Nat.mul (read64 x (62-i+63*j)) (binom 62 (62-i)))
      (Nat.shiftLeft (line x j i) width)
def area (x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => Nat.add (Nat.mul (line x (61-j) 63) (binom 61 (61-j)))
      (Nat.shiftLeft (area x j) (width*63))

structure PieceData where
  l : Nat
  r : Nat
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def poly (p : PieceData) (n d : Int) :=
  let x := n - p.l*d
  let y := p.r*d-n
  p.a*y^5+5*p.b*x*y^4+10*p.c*x^2*y^3+10*p.d*x^3*y^2+5*p.e*x^4*y+p.f*x^5

def denom (p : PieceData) := ((p.r:Int)-p.l)^5

/-- Homogeneous comparison at X and Y = X^63. The ten units pay for
    at most eight divisions in clearDirect, the floor of the profile
    controls and the floor in the radial degree elevation. -/
def score (z : Box) (x : Nat) (p m : PieceData) :=
  let a := ((Q:Int)+z.r)+((Q:Int)+z.t)*X
  let b := ((Q:Int)-z.r)+((Q:Int)-z.t)*X
  let w := (z.u:Int)+z.v*Y
  let u := (U:Int)*(if z.inv then w else F)
  let d := E*(if z.inv then (Q:Int)^2*F else w)
  let h := B*a*b*(b^3*poly p (u*a) d*denom m + a^3*poly m (u*b) d*denom p) *
    (if z.inv then w^4 else F^3)
  let D := 2*(V:Int)*denom p*denom m*(if z.inv then (Q:Int)^19 else (Q:Int)^2*z.v^8)
  let k := if z.inv then 0 else 8
  let t := if z.inv then 9 else 8
  let h1 := h*E^52*F^(61+k-t)
  let charge := (z.v:Int)^k
  let a0 := (area x 62:Int) - (2:Int)^62 * E^62 * F^61
  D*w^k*a0 + charge*(h1 - 10*D*E^62*F^(61+k))

def passes (n : Nat) (a : Int) :=
  decide (0 ≤ a) && Nat.land a.toNat ((2^(width-1))*Bisect.many width n) == 0

def bounded (p : PieceData) :=
  decide (p.l < p.r ∧ p.r ≤ T ∧ p.a.natAbs ≤ 2^112 ∧ p.b.natAbs ≤ 2^112 ∧
    p.c.natAbs ≤ 2^112 ∧ p.d.natAbs ≤ 2^112 ∧ p.e.natAbs ≤ 2^112 ∧ p.f.natAbs ≤ 2^112)

def segment (l : Nat) (p : Piece) : PieceData :=
  ⟨l,p.right,p.c0,p.c1,p.c2,p.c3,p.c4,p.c5⟩

/-- Compare two quintics on their common interval by restricting
    both Bernstein expansions to the same pair of endpoints. -/
def compare (p s : PieceData) :=
  let a := max p.l s.l
  let b := min p.r s.r
  let v := a+(b:Int)*X
  if b ≤ a then true else
    passes 6 (denom p * poly s v E - denom s * poly p v E)

def under (p : PieceData) : Nat → List Piece → Bool
  | _, [] => true
  | l, s :: ps => compare p (segment l s) && under p s.right ps

def covers (z : Box) (l h : Nat) (p : PieceData) :=
  bounded p &&
  (if z.inv then decide (p.l*Q^2 ≤ l*z.u*U ∧ min (T*Q^2) (h*z.v*U) ≤ p.r*Q^2)
   else decide (p.l*z.v ≤ l*U ∧ min (T*z.u) (h*U) ≤ p.r*z.u)) &&
  under p 0 pieces

def legal (z : Box) :=
  decide (z.r ≤ z.t ∧ z.t ≤ Q ∧ z.u ≤ z.v ∧ z.v ≤ Q ∧ 0 < z.v ∧ (z.inv = false → 0 < z.u))

def certify (z : Box) (x : Nat) (p m : PieceData) :=
  legal z && covers z (Q+z.r) (Q+z.t) p && covers z (Q-z.t) (Q-z.r) m &&
    passes (63*(61+(if z.inv then 0 else 8)+1)) (score z x p m)

def allBounded : Nat → List Piece → Bool
  | _, [] => true
  | l, s :: ps => bounded (segment l s) && allBounded s.right ps

theorem bounded_pieces : allBounded 0 pieces = true := by decide +kernel

inductive Plan : Tree → Box → Nat → Prop
  | simple (b : Box) (x : Nat) : Plan (.leaf .simple) b x
  | coarse (b : Box) (x : Nat) : Plan (.leaf .coarse) b x
  | tail (b : Box) (x : Nat) : Plan (.leaf .tail) b x
  | profile {b : Box} {x : Nat} (p m : PieceData) (h : certify b x p m = true) :
      Plan (.leaf .profile) b x
  | fork {v : Bool} {l r : Tree} {b : Box} {x : Nat}
      (hl : Plan l (b.child v false) (Bisect.divide v false x))
      (hr : Plan r (b.child v true) (Bisect.divide v true x)) :
      Plan (.fork v l r) b x

def Ready (i j : Nat) := j ∈ simpleRows[i]?.getD [] ∨ ∃ x,
  (initialOK (boxAt i j) (cachedGrid i j) x = true ∧ basicTree i j x = true) ∧
  Plan (treeAt i j) (boxAt i j) x

end Stage8Universal.D512.Candidate
