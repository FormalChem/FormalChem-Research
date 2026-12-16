import Stage7CClosure.RefinedGrid

namespace Stage7C.Signed

def unit : Nat := 2^128

/-- Endpoints are signed multiples of 2⁻¹²⁸, including after cancellation. -/
structure Range where
  lo : Int
  hi : Int

def point (k : Int) : Range := ⟨k,k⟩

def Range.neg (x : Range) : Range := ⟨-x.hi, -x.lo⟩
def Range.add (x y : Range) : Range := ⟨x.lo+y.lo, x.hi+y.hi⟩
def Range.sub (x y : Range) : Range := x.add y.neg

def Range.down (x : Range) (d : Nat) : Range := ⟨x.lo / d, -(-x.hi / (d:Int))⟩

def Range.prod (x y : Range) : Range :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d), max (max a b) (max c d)⟩

def Range.mul (x y : Range) := (x.prod y).down unit

def Range.scale (x : Range) (k : Nat) : Range := ⟨x.lo*k,x.hi*k⟩

def Range.inflate (x : Range) (e : Nat) : Range := ⟨x.lo-e,x.hi+e⟩

def Range.radius (x : Range) := max x.lo.natAbs x.hi.natAbs

def sum (f : Nat → Range) : Nat → Range
  | 0 => point 0
  | n+1 => (sum f n).add (f n)

def horner (x : Range) (f : Nat → Range) (start : Nat) : Nat → Range
  | 0 => point 0
  | n+1 => (f start).add (x.mul (horner x f (start+1) n))

def lowerSq (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => let v := lowerSq x n; v*v/unit

def upperSq (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => let v := upperSq x n; v*v/unit + 1

/-- Bound exp(-x) by repeated squaring of the tangent lower bound
and the reciprocal of the tangent to exp(x). -/
def decay (x : Range) : Range :=
  let a := x.lo.toNat
  let b := x.hi.toNat
  ⟨lowerSq (unit - (b / 2^36 + 1)) 36,
   upperSq (unit*unit*2^36 / (unit*2^36+a) + 1) 36⟩

end Stage7C.Signed
