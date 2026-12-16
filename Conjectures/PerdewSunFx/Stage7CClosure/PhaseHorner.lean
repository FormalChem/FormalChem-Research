import Stage7CClosure.PhaseArithmetic

namespace Stage7C.Phase.Horner
set_option exponentiation.threshold 1024

/-- The accumulator after k steps represents z - bias k. Increasing the
bias by 2^10 per step covers an argument up to 512 and a signed limb
of up to 2^320. Only natural arithmetic is needed inside the loop. -/
def bias (k : Nat) := Nat.shiftLeft 1 (320 + 10*k)

def code (k : Nat) (c : Int) (up : Bool) :=
  Nat.add (Nat.mul (Int.toNat (bias (k+1) + c)) unit) (if up then unit-1 else 0)

def step (a b m c z : Nat) :=
  let t := if Nat.ble m z then a else b
  Nat.shiftRight (Nat.sub (Nat.add c (Nat.mul t z)) (Nat.mul t m)) 256

def bound (a b : Nat) (c : Nat → Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => bias 0
  | k+1 => step a b (bias k) (c s k) (bound a b c (s+1) k)

def valid (x : Box) (f : Nat → Box) (n : Nat) :=
  decide (0 ≤ x.lo) && decide (x.lo ≤ x.hi) && decide (x.hi ≤ 512 * (unit:Int)) &&
  each (fun j => decide ((f j).radius ≤ bias 0)) n

def lower (f : Nat → Box) (s k : Nat) := code k (f s).lo false
def upper (f : Nat → Box) (s k : Nat) := code k (f s).hi true

def run (x : Box) (f : Nat → Box) (n : Nat) : Box :=
  let a := x.lo.toNat
  let b := x.hi.toNat
  let lo := bound a b (lower f) 0 n
  let hi := bound b a (upper f) 0 n
  ⟨(lo:Int)-bias n,(hi:Int)-bias n⟩

def eval (x : Box) (f : Nat → Box) (n : Nat) :=
  if valid x f n then run x f n else series x f 0 n

end Stage7C.Phase.Horner
