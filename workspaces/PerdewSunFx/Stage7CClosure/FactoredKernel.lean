import Stage7CClosure.FactoredEval

namespace Stage7C.Factored
open Signed

def decay60 (x : Range) : Range :=
  ⟨lowerSq (unit - (x.hi.toNat / 2^60 + 1)) 60,
   upperSq (unit*unit*2^60 / (unit*2^60+x.lo.toNat) + 1) 60⟩

/-- Enclosures of an endpoint value, a divided difference from that endpoint,
and the value at the variable argument. -/
structure Jet where
  base : Range
  slope : Range
  full : Range

def one := point (unit : Int)
def constJ (x : Range) : Jet := ⟨x,point 0,x⟩
def variableJ (x u : Range) : Jet := ⟨x,one,u⟩
def Jet.add (x y : Jet) : Jet := ⟨x.base.add y.base,x.slope.add y.slope,x.full.add y.full⟩
def Jet.mul (x y : Jet) : Jet :=
  ⟨x.base.mul y.base,(x.full.mul y.slope).add (x.slope.mul y.base),x.full.mul y.full⟩
def Jet.times (x : Jet) (v : Range) : Jet :=
  ⟨x.base.mul v,x.slope.mul v,x.full.mul v⟩
def Jet.pow (x : Jet) : Nat → Jet
  | 0 => constJ one
  | j+1 => (x.pow j).mul x
def Jet.decay (x : Jet) : Jet :=
  let e := decay60 x.full
  ⟨decay60 x.base,x.slope.mul e.neg,e⟩

def eBasis (u : Jet) (i j : Nat) : Jet :=
  let x := (u.mul u).times (pVal i)
  let h := (x.times (point (unit/2:Nat))).decay
  (((u.mul (x.pow j)).mul h).mul h).times (pPref i)
def yBasis (u : Jet) (i : Nat) := (u.times (yVal i)).decay.times (yPref i)

def sumJ (f : Nat → Jet) : Nat → Jet
  | 0 => constJ (point 0)
  | n+1 => (sumJ f n).add (f n)

def Table.entry (w : Table) (i j : Nat) := coeff (w.rows[j]?.getD (0,0)) i 0

/-- Radial columns use signed 160-bit limbs with 128 fractional bits. The
two products per time coefficient are checked before the time sweep. -/
structure Cache where
  endpoint : Coeff
  secant : Coeff
  values : List (Range × Range)

def load (p : Coeff) (i : Nat) : Range :=
  ⟨(limb p.1 160 i : Int) - 2^159, (limb p.2 160 i : Int) - 2^159⟩

def readJ (c : Cache) (i : Nat) (x : Jet) : Jet :=
  ⟨load c.endpoint i,load c.secant i,x.full⟩

def fits (c : Cache) (i : Nat) (x : Jet) :=
  inside x.base (load c.endpoint i) && inside x.slope (load c.secant i)

def valid (c : Cache) (u : Jet) :=
  each (fun i => each (fun k => fits c (7*i+k) (eBasis u i k)) 7) 8 &&
  each (fun i => fits c (56+i) (yBasis u i)) 14

def Jet.scale (x : Jet) (k : Nat) : Jet :=
  ⟨x.base.scale k,x.slope.scale k,x.full.scale k⟩

def project (w : Table) (v : Cache) (u : Jet) (j : Nat) : Jet :=
  ((sumJ (fun i => sumJ (fun k => (readJ v (7*i+k) (eBasis u i k)).times (w.entry (7*i+k) j)) 7) 8).add
    (sumJ (fun i => (readJ v (56+i) (yBasis u i)).times (w.entry (56+i) j)) 14)).scale (64^j)

/-- Check the dot products separately from the Horner pass. This keeps the
large packed tables out of the recursive time evaluation. -/
def dot (row data : Coeff) :=
  let entry := fun i => (load data i).mul (coeff row i 0)
  (sum (fun i => sum (fun k => entry (7*i+k)) 7) 8).add
    (sum (fun i => entry (56+i)) 14)

def products (v : Cache) : Nat → List Coeff → List (Range × Range) → Bool
  | _,[],[] => true
  | j,x::xs,y::ys =>
    inside ((dot x v.endpoint).scale (64^j)) y.1 && inside ((dot x v.secant).scale (64^j)) y.2 &&
      products v (j+1) xs ys
  | _,_,_ => false

def Cache.get (v : Cache) (j : Nat) :=
  v.values[j]?.getD (point 0,point 0)

def evalJ (x : Jet) (f : Nat → Range) (start : Nat) : Nat → Jet
  | 0 => constJ (point 0)
  | n+1 => (constJ (f start)).add (x.mul (evalJ x f (start+1) n))

def bias (T : Jet) (v : Range) :=
  T.mul ((constJ one).add (((constJ one).add T).times (alpha.mul v).neg))

def timeBound (w : Table) (v : Cache) (u : Jet) (k : Int) (a b : Nat) (right : Bool) : Range :=
  let s := if right then b else a
  let X := variableJ ((logPos s).sub (point w.m)) (delta w.m a b)
  let t : Range := ⟨a,b⟩
  let T : Jet := ⟨point s,(t.scale 8).neg,t⟩
  let K := evalJ X (fun j => (v.get j).1) 0 w.rows.length
  let F := (T.mul T).mul ((bias T u.base).add ((K.add (constJ (point k))).times (point (2*unit:Nat))))
  F.base.add ((X.full.sub X.base).mul F.slope)

def slopeBound (w : Table) (v : Cache) (a b : Nat) :=
  let t : Range := ⟨a,b⟩
  let K := horner (delta w.m a b) (fun j => (v.get j).2) 0 w.rows.length
  (t.mul t).mul ((K.scale 2).sub ((t.mul alpha).mul (one.add t)))

def argU (c d : Nat) (right : Bool) : Jet :=
  let l := (c*2^111:Nat)
  let r := (d*2^111:Nat)
  variableJ (point (if right then r else l : Nat)) ⟨l,r⟩

def safe (w : Table) (a b : Nat) :=
  decide (0 < a) && decide (a ≤ b) && decide (b ≤ unit) &&
    decide ((delta w.m a b).radius ≤ w.r)

def qLeft (s : Segment) : Rat := s.a / 2^35
def qRight (s : Segment) : Rat := s.b / 2^35

def compareAt (s : Segment) (m c v : Rat) : Bool :=
  decide ((m*v+c)*(qRight s-qLeft s)*2^48 ≤
    (qRight s-v)*s.x + (v-qLeft s)*s.y)

def checkSegment (a b m c : Rat) (s : Segment) : Bool :=
  let l := max a (qLeft s)
  let r := min b (qRight s)
  decide (r < l) || (compareAt s m c l && compareAt s m c r)

/-- The price line need only be checked on the clipped segments. -/
def line (a b m z : Rat) : List Segment → Bool
  | [] => false
  | x::xs =>
    decide (x.a < x.b) && decide (qLeft x ≤ a) &&
    decide (a < qRight x) &&
    checkSegment a b m z x &&
    (decide (b ≤ qRight x) || line (qRight x) b m z xs)

def priced (c d h idx : Nat) (right : Bool) (slope : Range) :=
  let m : Rat := (if right then slope.lo else slope.hi : Int) / (2^128:Rat)
  let a := (c:Rat)/2^17
  let b := (d:Rat)/2^17
  let z := (h:Rat)/2^120 - m * (if right then b else a)
  line a b m z (segments.drop idx)

def charge (g a b c d : Nat) : Int :=
  ↑(Dyad.rest g (a*2^224) (b*2^224) (Dyad.radial c) (Dyad.radial d) / 2^224 + 1 : Nat)

abbrev Times := List (Nat × Bool)
def sweepT (w : Table) (v : Cache) (u : Jet) (h q : Nat) (k : Int) (a b : Nat) : Times → List Bool
  | [] => [a == b]
  | (r,right)::more =>
    (safe w a r && decide ((timeBound w v u k a r right).hi + (↑q : Int)*2^28 ≤ (↑h : Int)*2^8))
    :: sweepT w v u h q k r b more

abbrev Piece := Nat × Nat × Nat × Bool × Cache × Times

end Stage7C.Factored
