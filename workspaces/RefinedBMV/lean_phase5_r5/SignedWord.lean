import IdentityKernel
namespace RefinedBMV.Phase5R5.Kronecker

structure Signed where
  neg : Bool
  mag : Nat

def Signed.plus (a b : Signed) : Signed :=
  if a.neg == b.neg then ⟨a.neg, Nat.add a.mag b.mag⟩
  else if Nat.ble b.mag a.mag then ⟨a.neg,Nat.sub a.mag b.mag⟩
  else ⟨b.neg,Nat.sub b.mag a.mag⟩

def Signed.times (a b : Signed) : Signed :=
  ⟨a.neg != b.neg, Nat.mul a.mag b.mag⟩

def Signed.power (a : Signed) (n : Nat) : Signed :=
  ⟨a.neg && (n%2 == 1), Nat.pow a.mag n⟩

def Signed.read (a : Signed) : Int :=
  if a.neg then -(a.mag:Int) else (a.mag:Int)

def Formula.signed : Formula → Signed
  | .var u => ⟨false,Nat.pow B u.key⟩
  | .lit k => ⟨decide (k < 0),k.natAbs⟩
  | .plus p q => p.signed.plus q.signed
  | .opp p => ⟨!p.signed.neg,p.signed.mag⟩
  | .times p q => p.signed.times q.signed
  | .power p n => p.signed.power n

end RefinedBMV.Phase5R5.Kronecker
namespace RefinedBMV.Phase5R5
namespace Dense
def base : Nat := 2^64
structure Part where
  pos : Nat
  val : Nat

def join (l r : Part) : Part :=
  let m := min l.pos r.pos
  ⟨m, Nat.add (Nat.mul l.val (Nat.pow base (l.pos-m))) (Nat.mul r.val (Nat.pow base (r.pos-m)))⟩

def reduceParts : List Part → List Part
  | a::b::xs => join a b :: reduceParts xs
  | xs => xs

def finish : Nat → List Part → Nat
  | 0,l => (l.map fun x => Nat.mul x.val (Nat.pow base x.pos)).sum
  | k+1,l => finish k (reduceParts l)

def posX (x : Knot) := 13*((x.b+12).toNat/4+19*x.a.toNat)
def posY (y : Strip) := 13*19*19*((y.b+4).toNat/4+19*y.a.toNat)

def sumCode (s : AffineSource) : Int :=
  let A := Nat.pow 2 (s.width*13)
  let band := s.xs.zipIdx.map fun (x,i) => (posX x, Nat.pow A i)
  let bias := Nat.mul (offset s.width base 13)
    (finish 8 (s.xs.map fun x => ⟨posX x,1⟩))
  let neg := finish 8 (s.ys.map fun y => ⟨posY y,bias⟩)
  let pos := finish 8 (s.ys.map fun y => ⟨posY y,finish 8 (band.map fun v =>
    ⟨v.1,extract s.width base (Nat.mod (Nat.div y.payload v.2) A)⟩)⟩)
  (pos:Int) - neg
end Dense
end RefinedBMV.Phase5R5

namespace RefinedBMV.Phase5R5.Kronecker
def checkSigned (s : AffineSource) (p : Formula) :=
  axesOK s && valid p.degrees && Nat.ble (sourceBound s + p.sizeBound + 1) B &&
    decide (Dense.sumCode s = p.signed.read)
end RefinedBMV.Phase5R5.Kronecker

namespace RefinedBMV.Phase5R5.Dense
def sparse (w : Nat) (x : List Knot) (y : Strip) : Nat :=
  let A := Nat.pow 2 (w*13)
  let band := x.zipIdx.map fun (x,i) => (posX x, Nat.pow A i)
  finish 8 (band.map fun v => ⟨v.1,extract w base (Nat.mod (Nat.div y.payload v.2) A)⟩)

def correction (w : Nat) (x : List Knot) : Nat :=
  Nat.mul (offset w base 13) (finish 8 (x.map fun k => ⟨posX k,1⟩))


def initial (s : AffineSource) (n : Nat) :=
  (s.ys.take n).map (sparse s.width s.xs)

def resumed (s : AffineSource) (n : Nat) (xs : List Nat) : Int :=
  let ys := (s.ys.take n).zipWith (fun y k => Part.mk (posY y) k) xs
  let tail := (s.ys.drop n).map fun y => Part.mk (posY y) (sparse s.width s.xs y)
  let neg := finish 8 (s.ys.map fun y => ⟨posY y,correction s.width s.xs⟩)
  (finish 8 (ys ++ tail) : Int) - neg

end RefinedBMV.Phase5R5.Dense
