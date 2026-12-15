import WordKernel
namespace RefinedBMV.Phase5R5.Kronecker

def B : Nat := 2^64

structure Exponents where
  m : Nat
  p : Nat
  a : Nat
  q : Nat
  b : Nat

def Exponents.plus (u w : Exponents) : Exponents :=
  ⟨u.m+w.m,u.p+w.p,u.a+w.a,u.q+w.q,u.b+w.b⟩

def Exponents.maxima (u w : Exponents) : Exponents :=
  ⟨max u.m w.m,max u.p w.p,max u.a w.a,max u.q w.q,max u.b w.b⟩

def Within (u w : Exponents) : Prop :=
  u.m ≤ w.m ∧ u.p ≤ w.p ∧ u.a ≤ w.a ∧ u.q ≤ w.q ∧ u.b ≤ w.b

def Exponents.key (u : Exponents) := u.m + 13*(u.p + 19*(u.a + 19*(u.q + 19*u.b)))

structure Seg where
  k : Nat
  v : Int
def combine (l r : Seg) : Seg :=
  let m := min l.k r.k
  ⟨m,l.v * (Nat.pow B (l.k-m) : Int) + r.v * (Nat.pow B (r.k-m) : Int)⟩
def unite : List Seg → List Seg
  | a :: b :: t => combine a b :: unite t
  | l => l
def finish : Nat → List Seg → Int
  | 0, l => (l.map fun s => s.v * (Nat.pow B s.k : Int)).sum
  | n+1, l => finish n (unite l)
def packed (s : AffineSource) : Int :=
  let A := Nat.pow 2 (s.width*13)
  let bias := offset s.width B 13
  finish 8 (s.ys.map fun y =>
    ⟨13*19*19*((y.b+4).toNat/4+19*y.a.toNat),
    finish 8 (s.xs.zipIdx.map fun (x,i) =>
      let v := (y.payload / Nat.pow A i) % A
      ⟨13*((x.b+12).toNat/4 + 19*x.a.toNat),
        (extract s.width B v : Int) - bias⟩)⟩)

def cap : Exponents := ⟨12,18,18,18,18⟩

def valid (e : Exponents) : Bool :=
  e.m ≤ 12 && e.p ≤ 18 && e.a ≤ 18 && e.q ≤ 18 && e.b ≤ 18

def axisOK (offset : Int) (a b : Int) : Bool :=
  (0 ≤ a && a ≤ 18) && ((0 ≤ b+offset && b+offset ≤ 72) && (b+offset)%4 == 0)

def axesOK (s : AffineSource) :=
  (s.xs.all fun x => axisOK 12 x.a x.b) && (s.ys.all fun y => axisOK 4 y.a y.b)

def sourceBound (s : AffineSource) := s.ys.length * (s.xs.length * (13 * 2^s.width))

inductive Formula where
  | var : Exponents → Formula
  | lit : Int → Formula
  | plus : Formula → Formula → Formula
  | opp : Formula → Formula
  | times : Formula → Formula → Formula
  | power : Formula → Nat → Formula

instance (n : Nat) : OfNat Formula n := ⟨.lit n⟩
instance : Add Formula := ⟨.plus⟩
instance : Mul Formula := ⟨.times⟩
instance : Neg Formula := ⟨.opp⟩
instance : Sub Formula := ⟨fun p q => .plus p (.opp q)⟩
instance : Pow Formula Nat := ⟨.power⟩

def Exponents.times (e : Exponents) (n : Nat) :=
  Exponents.mk (e.m*n) (e.p*n) (e.a*n) (e.q*n) (e.b*n)

def Formula.word : Formula → Int
  | .var u => Nat.pow B u.key
  | .lit c => c
  | .plus p q => p.word + q.word
  | .opp p => -p.word
  | .times p q => p.word * q.word
  | .power p n => p.word ^ n

def Formula.sizeBound : Formula → Nat
  | .var _ => 1
  | .lit c => c.natAbs
  | .plus p q => p.sizeBound + q.sizeBound
  | .opp p => p.sizeBound
  | .times p q => p.sizeBound * q.sizeBound
  | .power p n => p.sizeBound ^ n

def Formula.degrees : Formula → Exponents
  | .var u => u
  | .lit _ => ⟨0,0,0,0,0⟩
  | .plus p q => p.degrees.maxima q.degrees
  | .opp p => p.degrees
  | .times p q => p.degrees.plus q.degrees
  | .power p n => p.degrees.times n

def formal (f : Formula → Formula → Formula → Formula → Formula → Formula) :=
  f (.var ⟨1,0,0,0,0⟩) (.var ⟨0,1,0,0,0⟩) (.var ⟨0,0,1,0,0⟩)
    (.var ⟨0,0,0,1,0⟩) (.var ⟨0,0,0,0,1⟩)

def identityOK (s : AffineSource) (p : Formula) :=
  axesOK s && valid p.degrees && Nat.ble (sourceBound s + p.sizeBound + 1) B &&
  decide (packed s = p.word)

end RefinedBMV.Phase5R5.Kronecker
