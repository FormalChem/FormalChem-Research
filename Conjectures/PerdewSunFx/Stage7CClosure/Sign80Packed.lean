import Stage7CClosure.Sign80Eval

namespace Stage7C.Sign80.Packed
open Phase
set_option exponentiation.threshold 4096

/-- Integer polynomial in the scaled argument. The common denominator
is 2^(13*80), including the fixed point scale of the coefficients. -/
def base : Nat := 2^1664
def cap : Nat := 2^122
def poly (g : Gaussian) (f : Box → Nat) (x : Nat) :=
  total (fun i => f (g.coeff i) * unit80^(12-i) * x^i) g.degree

def fits (g : Gaussian) :=
  Nat.ble g.rate.hi.toNat (2^100) && Nat.ble (poly g Signed.Range.radius cap) (base - cap - 1)

structure Term where
  p : Nat
  q : Nat
  tail : Nat
  lp : Nat
  ln : Nat
  hp : Nat
  hn : Nat
  deriving DecidableEq

def lp (r : Box) := r.lo.toNat
def ln (r : Box) := (-r.lo).toNat
def hp (r : Box) := r.hi.toNat
def hn (r : Box) := (-r.hi).toNat

def pack (g : Gaussian) : Term :=
  ⟨g.rate.lo.toNat,g.rate.hi.toNat,tailWeight80 g,
   poly g lp base,poly g ln base,poly g hp base,poly g hn base⟩

/-- Since X ≡ x modulo X - x, the residue is exact whenever the
value at x is smaller than the modulus. -/
def atArg (word x : Nat) := Nat.mod word (Nat.sub base x)
def low (a b : Nat) := Nat.shiftRight (Nat.mul a b) 80
def high (a b : Nat) := Nat.shiftRight (Nat.add (Nat.mul a b) (2^80-1)) 80

def expo (a b : Nat) :=
  let z := Radix.estimate (Nat.shiftLeft a 176)
  let h := Nat.add z (2^30)
  (Nat.sub z (Nat.add (2^30+1) (Nat.shiftRight (Nat.mul h (Nat.sub b a)) 80)), h)

/-- The two signed endpoints are stored as differences, so no natural
subtraction is needed until after summation. -/
structure Acc where
  l : Nat
  m : Nat
  h : Nat
  n : Nat

def plus (a b : Acc) : Acc :=
  ⟨Nat.add a.l b.l,Nat.add a.m b.m,Nat.add a.h b.h,Nat.add a.n b.n⟩

def evaluate (x : Term) (c d : Nat) : Acc :=
  let a := low x.p c
  if Nat.ble (64*unit80) a then
    let v := Nat.shiftLeft x.tail 1216
    ⟨0,v,v,0⟩
  else
    let b := high x.q d
    let e := expo a b
    ⟨Nat.mul e.1 (atArg x.lp a),Nat.mul e.2 (atArg x.ln b),
     Nat.mul e.2 (atArg x.hp b),Nat.mul e.1 (atArg x.hn a)⟩

def applyAll (l : List Term) (c d : Nat) :=
  l.foldr (fun g z => plus (evaluate g c d) z) (Acc.mk 0 0 0 0)

def unpack (v : Acc) : Box :=
  (Signed.Range.mk ((v.l:Int)-v.m) ((v.h:Int)-v.n)).down (2^1216)

end Stage7C.Sign80.Packed
