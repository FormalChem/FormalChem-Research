import RadixCore
import Records

set_option maxHeartbeats 1500000

namespace RefinedBMV.Phase7H.Newton.Code

/-- The last coordinate counts the total degree in the three gap variables.
Within a homogeneous expression the two explicit exponents determine the third. -/
structure Index where
  b : Nat
  x : Nat
  c : Nat
  y : Nat
  n : Nat
  v : Nat
  s : Nat
  deg : Nat

def Index.add (a b : Index) : Index :=
  ⟨a.b+b.b,a.x+b.x,a.c+b.c,a.y+b.y,a.n+b.n,a.v+b.v,a.s+b.s,a.deg+b.deg⟩

def Index.merge (a b : Index) : Index :=
  ⟨max a.b b.b,max a.x b.x,max a.c b.c,max a.y b.y,max a.n b.n,max a.v b.v,
    max a.s b.s,a.deg⟩

def Index.Fits (a d : Index) : Prop :=
  a.b ≤ d.b ∧ a.x ≤ d.x ∧ a.c ≤ d.c ∧ a.y ≤ d.y ∧ a.n ≤ d.n ∧
  a.v ≤ d.v ∧ a.s ≤ d.s ∧ a.deg = d.deg

def Index.key (a : Index) :=
  a.b + 18*(a.x + 6*(a.c + 14*(a.y + 10*(a.n + 10*(a.v + 6*a.s)))))

def Index.read (i : Nat) : Index :=
  ⟨i%18,i/18%6,i/108%14,i/1512%10,i/15120%10,i/151200%6,i/907200,5⟩

def size : Nat := 5443200

def Index.small (a : Index) :=
  a.b < 18 && a.x < 6 && a.c < 14 && a.y < 10 && a.n < 10 &&
    a.v < 6 && a.s < 6 && a.deg == 5

structure Packed where
  d : Index
  mass : Nat
  raw : Int
  ok : Bool

def Packed.add (a b : Packed) : Packed :=
  ⟨a.d.merge b.d, a.mass+b.mass, a.raw+b.raw, a.ok && b.ok && a.d.deg == b.d.deg⟩

def Packed.neg (a : Packed) : Packed := ⟨a.d,a.mass,-a.raw,a.ok⟩

def Packed.mul (a b : Packed) : Packed :=
  ⟨a.d.add b.d, a.mass*b.mass, a.raw*b.raw, a.ok && b.ok⟩

def Packed.lit (n : Nat) : Packed := ⟨⟨0,0,0,0,0,0,0,0⟩,n,n,true⟩

def Packed.pow (a : Packed) : Nat → Packed
  | 0 => .lit 1
  | n+1 => (a.pow n).mul a

inductive Term
  | lit (n : Nat)
  | var (a : Index)
  | add (a b : Term)
  | neg (a : Term)
  | mul (a b : Term)
  | pow (a : Term) (n : Nat)

instance (n : Nat) : OfNat Term n := ⟨Term.lit n⟩
instance : Add Term := ⟨Term.add⟩
instance : Sub Term := ⟨fun a b => a.add b.neg⟩
instance : Mul Term := ⟨Term.mul⟩
instance : Pow Term Nat := ⟨Term.pow⟩

def Term.run (B : Nat) : Term → Packed
  | .lit n => .lit n
  | .var a => ⟨a,1,(B^a.key:Nat),a.s+a.v ≤ a.deg⟩
  | .add a b => (a.run B).add (b.run B)
  | .neg a => (a.run B).neg
  | .mul a b => (a.run B).mul (b.run B)
  | .pow a n => (a.run B).pow n

/- Arithmetic expressions for the cleared weights, with each operation
transported to the group algebra by the lemmas below. -/
inductive RowId
  | r113 | r122 | r131 | r212 | r221 | r311

namespace Symbolic

structure Args where
  n : Term
  b : Term
  c : Term
  x : Term
  y : Term

variable (z : Args)

def disc := (z.b-1)*(z.b*z.c-1)*(z.b*z.c-z.b)

def mass := (z.n+1)*(z.n+2)*(z.n+3)*(z.n+4)

def d0 := 24*(disc z)^0*1*1^4
def d1 := 24*(disc z)^0*z.x^5*z.b^4
def d2 := 24*(disc z)^0*(z.x*z.y)^5*(z.b*z.c)^4

def d00 := 24*(z.n+4)*(disc z)^1*1*1^3
def d01 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d1 z - d0 z)
def d02 := (z.b-1)*(z.b*z.c-z.b)*(d2 z - d0 z)
def d11 := 24*(z.n+4)*(disc z)^1*z.x^5*z.b^3
def d12 := (z.b-1)*(z.b*z.c-1)*(d2 z - d1 z)
def d22 := 24*(z.n+4)*(disc z)^1*(z.x*z.y)^5*(z.b*z.c)^3

def d000 := 12*(z.n+3)*(z.n+4)*(disc z)^2*1*1^2
def d001 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d01 z - d00 z)
def d002 := (z.b-1)*(z.b*z.c-z.b)*(d02 z - d00 z)
def d011 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d11 z - d01 z)
def d012 := (z.b-1)*(z.b*z.c-z.b)*(d12 z - d01 z)
def d022 := (z.b-1)*(z.b*z.c-z.b)*(d22 z - d02 z)
def d111 := 12*(z.n+3)*(z.n+4)*(disc z)^2*z.x^5*z.b^2
def d112 := (z.b-1)*(z.b*z.c-1)*(d12 z - d11 z)
def d122 := (z.b-1)*(z.b*z.c-1)*(d22 z - d12 z)
def d222 := 12*(z.n+3)*(z.n+4)*(disc z)^2*(z.x*z.y)^5*(z.b*z.c)^2

def d0000 := 4*(z.n+2)*(z.n+3)*(z.n+4)*(disc z)^3*1*1^1
def d0001 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d001 z - d000 z)
def d0002 := (z.b-1)*(z.b*z.c-z.b)*(d002 z - d000 z)
def d0011 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d011 z - d001 z)
def d0012 := (z.b-1)*(z.b*z.c-z.b)*(d012 z - d001 z)
def d0022 := (z.b-1)*(z.b*z.c-z.b)*(d022 z - d002 z)
def d0111 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d111 z - d011 z)
def d0112 := (z.b-1)*(z.b*z.c-z.b)*(d112 z - d011 z)
def d0122 := (z.b-1)*(z.b*z.c-z.b)*(d122 z - d012 z)
def d0222 := (z.b-1)*(z.b*z.c-z.b)*(d222 z - d022 z)
def d1111 := 4*(z.n+2)*(z.n+3)*(z.n+4)*(disc z)^3*z.x^5*z.b^1
def d1112 := (z.b-1)*(z.b*z.c-1)*(d112 z - d111 z)
def d1122 := (z.b-1)*(z.b*z.c-1)*(d122 z - d112 z)
def d1222 := (z.b-1)*(z.b*z.c-1)*(d222 z - d122 z)
def d2222 := 4*(z.n+2)*(z.n+3)*(z.n+4)*(disc z)^3*(z.x*z.y)^5*(z.b*z.c)^1

def d00001 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d0001 z - d0000 z)
def d00002 := (z.b-1)*(z.b*z.c-z.b)*(d0002 z - d0000 z)
def d00011 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d0011 z - d0001 z)
def d00012 := (z.b-1)*(z.b*z.c-z.b)*(d0012 z - d0001 z)
def d00022 := (z.b-1)*(z.b*z.c-z.b)*(d0022 z - d0002 z)
def d00111 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d0111 z - d0011 z)
def d00112 := (z.b-1)*(z.b*z.c-z.b)*(d0112 z - d0011 z)
def d00122 := (z.b-1)*(z.b*z.c-z.b)*(d0122 z - d0012 z)
def d00222 := (z.b-1)*(z.b*z.c-z.b)*(d0222 z - d0022 z)
def d01111 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d1111 z - d0111 z)
def d01112 := (z.b-1)*(z.b*z.c-z.b)*(d1112 z - d0111 z)
def d01122 := (z.b-1)*(z.b*z.c-z.b)*(d1122 z - d0112 z)
def d01222 := (z.b-1)*(z.b*z.c-z.b)*(d1222 z - d0122 z)
def d02222 := (z.b-1)*(z.b*z.c-z.b)*(d2222 z - d0222 z)
def d11112 := (z.b-1)*(z.b*z.c-1)*(d1112 z - d1111 z)
def d11122 := (z.b-1)*(z.b*z.c-1)*(d1122 z - d1112 z)
def d11222 := (z.b-1)*(z.b*z.c-1)*(d1222 z - d1122 z)
def d12222 := (z.b-1)*(z.b*z.c-1)*(d2222 z - d1222 z)

def w014 := d12222 z - (disc z)^4*(mass z)*z.x^5*z.y^4
def w023 := d11222 z - (disc z)^4*(mass z)*z.x^5*z.y^3
def w032 := d11122 z - (disc z)^4*(mass z)*z.x^5*z.y^2
def w041 := d11112 z - (disc z)^4*(mass z)*z.x^5*z.y^1
def w104 := d02222 z - (disc z)^4*(mass z)*z.x^4*z.y^4
def w113 := d01222 z - (disc z)^4*(mass z)*z.x^4*z.y^3
def w122 := d01122 z - (disc z)^4*(mass z)*z.x^4*z.y^2
def w131 := d01112 z - (disc z)^4*(mass z)*z.x^4*z.y^1
def w140 := d01111 z - (disc z)^4*(mass z)*z.x^4*z.y^0
def w203 := d00222 z - (disc z)^4*(mass z)*z.x^3*z.y^3
def w212 := d00122 z - (disc z)^4*(mass z)*z.x^3*z.y^2
def w221 := d00112 z - (disc z)^4*(mass z)*z.x^3*z.y^1
def w230 := d00111 z - (disc z)^4*(mass z)*z.x^3*z.y^0
def w302 := d00022 z - (disc z)^4*(mass z)*z.x^2*z.y^2
def w311 := d00012 z - (disc z)^4*(mass z)*z.x^2*z.y^1
def w320 := d00011 z - (disc z)^4*(mass z)*z.x^2*z.y^0
def w401 := d00002 z - (disc z)^4*(mass z)*z.x^1*z.y^1
def w410 := d00001 z - (disc z)^4*(mass z)*z.x^1*z.y^0

def poly (p : Args) (x y z : Term) : RowId → Term
  | .r113 =>
    (w032 p*y^3*z^2) + 3*(w041 p*y^4*z) + (w122 p*x*y^2*z^2) - 2*(w131 p*x*y^3*z) + (w140 p*x*y^4) + (w212 p*x^2*y*z^2) - 2*(w221 p*x^2*y^2*z) + (w230 p*x^2*y^3) + (w302 p*x^3*z^2) - 2*(w311 p*x^3*y*z) + (w320 p*x^3*y^2) + 3*(w401 p*x^4*z) + (w410 p*x^4*y)
  | .r122 =>
    3*(w023 p*y^2*z^3) + 3*(w032 p*y^3*z^2) + 2*(w113 p*x*y*z^3) - 4*(w122 p*x*y^2*z^2) + 2*(w131 p*x*y^3*z) + (w203 p*x^2*z^3) - (w212 p*x^2*y*z^2) - (w221 p*x^2*y^2*z) + (w230 p*x^2*y^3) + 2*(w302 p*x^3*z^2) - 4*(w311 p*x^3*y*z) + 2*(w320 p*x^3*y^2) + 3*(w401 p*x^4*z) + 3*(w410 p*x^4*y)
  | .r131 =>
    3*(w014 p*y*z^4) + (w023 p*y^2*z^3) + (w104 p*x*z^4) - 2*(w113 p*x*y*z^3) + (w122 p*x*y^2*z^2) + (w203 p*x^2*z^3) - 2*(w212 p*x^2*y*z^2) + (w221 p*x^2*y^2*z) + (w302 p*x^3*z^2) - 2*(w311 p*x^3*y*z) + (w320 p*x^3*y^2) + (w401 p*x^4*z) + 3*(w410 p*x^4*y)
  | .r212 =>
    (w023 p*y^2*z^3) + 2*(w032 p*y^3*z^2) + 3*(w041 p*y^4*z) + 2*(w113 p*x*y*z^3) - (w122 p*x*y^2*z^2) - 4*(w131 p*x*y^3*z) + 3*(w140 p*x*y^4) + 3*(w203 p*x^2*z^3) - 4*(w212 p*x^2*y*z^2) - (w221 p*x^2*y^2*z) + 2*(w230 p*x^2*y^3) + 3*(w302 p*x^3*z^2) + 2*(w311 p*x^3*y*z) + (w320 p*x^3*y^2)
  | .r221 =>
    3*(w014 p*y*z^4) + 2*(w023 p*y^2*z^3) + (w032 p*y^3*z^2) + 3*(w104 p*x*z^4) - 4*(w113 p*x*y*z^3) - (w122 p*x*y^2*z^2) + 2*(w131 p*x*y^3*z) + 2*(w203 p*x^2*z^3) - (w212 p*x^2*y*z^2) - 4*(w221 p*x^2*y^2*z) + 3*(w230 p*x^2*y^3) + (w302 p*x^3*z^2) + 2*(w311 p*x^3*y*z) + 3*(w320 p*x^3*y^2)
  | .r311 =>
    (w014 p*y*z^4) + (w023 p*y^2*z^3) + (w032 p*y^3*z^2) + (w041 p*y^4*z) + 3*(w104 p*x*z^4) - 2*(w113 p*x*y*z^3) - 2*(w122 p*x*y^2*z^2) - 2*(w131 p*x*y^3*z) + 3*(w140 p*x*y^4) + (w203 p*x^2*z^3) + (w212 p*x^2*y*z^2) + (w221 p*x^2*y^2*z) + (w230 p*x^2*y^3)

def gaps (z : Args) (s v w : Term) : Chart → Term × Term × Term
  | .first =>
    let l := (z.b-1)*z.n*z.y*(s+v)
    let m := z.b*(z.c-1)*z.n*z.y*v
    let r := z.b*z.c*w
    (l+m+r,m+r,r)
  | .second =>
    let l := (z.b-1)*z.n*z.y*v
    let m := z.b*(z.c-1)*z.n*z.y*(s+v)
    let r := z.b*z.c*w
    (l+m+r,m+r,r)
  | .c102 =>
    let l := z.b*(z.c-1)*z.y*s
    let m := z.b*(z.c-1)*z.y*v
    let r := (z.b*z.c-1)*w
    (m+r,l+m+r,r)
  | .c120 =>
    let l := z.b*(z.c-1)*s
    let m := (z.b-1)*v
    let r := (z.b-1)*w
    (r,l+m+r,m+r)
  | .c201 => (v+w,w,s+v+w)
  | .c210 => (w,v+w,s+v+w)
  | .c021 => (s+v+w,w,v+w)


def arg : Args :=
  ⟨.var ⟨0,0,0,0,1,0,0,0⟩, .var ⟨1,0,0,0,0,0,0,0⟩, .var ⟨0,0,1,0,0,0,0,0⟩,
   .var ⟨0,1,0,0,0,0,0,0⟩, .var ⟨0,0,0,1,0,0,0,0⟩⟩

def S : Term := .var ⟨0,0,0,0,0,0,1,1⟩
def V : Term := .var ⟨0,0,0,0,0,1,0,1⟩
def W : Term := .var ⟨0,0,0,0,0,0,0,1⟩

def row (q : Chart) (k : RowId) : Term :=
  let a := gaps arg S V W q
  poly arg a.1 a.2.1 a.2.2 k

end Symbolic


structure Axes where
  x : Nat
  y : Nat

def flag (x i : Nat) := (x / 2^i) % 2

def pattern (B n x : Nat) : Nat :=
  (List.range n).foldr (fun i a => flag x i + B*a) 0

def Axes.mask (a : Axes) (B : Nat) :=
  pattern B 108 a.x * pattern (B^108) 140 a.y *
    (((B^15120)^360 - 1) / (B^15120 - 1))

def bits := 40
def radix := 2^bits
def bias := 2^(bits-2)

def Axes.word (a : Axes) (u : Packed) :=
  u.raw + (↑(bias * a.mask radix) : Int)

def Axes.check (a : Axes) (q : Chart) (k : RowId) : Bool :=
  let u := (Symbolic.row q k).run radix
  let w := a.word u
  u.ok && u.d.small && u.mass < bias && 0 ≤ w &&
    (w.toNat &&& ((2*bias-1)*a.mask radix)) == w.toNat

end RefinedBMV.Phase7H.Newton.Code
