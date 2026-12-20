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

/-- The only two polynomial lengths in the certificate. Literal indices keep
the kernel from rebuilding the two recursion arguments at each step. -/
def fixed (a b : Nat) (c : Nat → Nat → Nat) (n : Nat) :=
  if n == 7 then
    step a b (bias 6) (c 0 6)
    (step a b (bias 5) (c 1 5)
    (step a b (bias 4) (c 2 4)
    (step a b (bias 3) (c 3 3)
    (step a b (bias 2) (c 4 2)
    (step a b (bias 1) (c 5 1)
    (step a b (bias 0) (c 6 0)
    (bias 0)))))))
  else
  if n == 13 then
    step a b (bias 12) (c 0 12)
    (step a b (bias 11) (c 1 11)
    (step a b (bias 10) (c 2 10)
    (step a b (bias 9) (c 3 9)
    (step a b (bias 8) (c 4 8)
    (step a b (bias 7) (c 5 7)
    (step a b (bias 6) (c 6 6)
    (step a b (bias 5) (c 7 5)
    (step a b (bias 4) (c 8 4)
    (step a b (bias 3) (c 9 3)
    (step a b (bias 2) (c 10 2)
    (step a b (bias 1) (c 11 1)
    (step a b (bias 0) (c 12 0)
    (bias 0)))))))))))))
  else
    bound a b c 0 n

theorem fixed_eq (a b : Nat) (c : Nat → Nat → Nat) (n : Nat) :
    fixed a b c n = bound a b c 0 n := by
  unfold fixed
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    rfl
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    rfl
  · rfl

def valid (x : Box) (f : Nat → Box) (n : Nat) :=
  decide (0 ≤ x.lo) && decide (x.lo ≤ x.hi) && decide (x.hi ≤ 512 * (unit:Int)) &&
  each (fun j => decide ((f j).radius ≤ bias 0)) n

def lower (f : Nat → Box) (s k : Nat) := code k (f s).lo false
def upper (f : Nat → Box) (s k : Nat) := code k (f s).hi true

def run (x : Box) (f : Nat → Box) (n : Nat) : Box :=
  let a := x.lo.toNat
  let b := x.hi.toNat
  let lo := fixed a b (lower f) n
  let hi := fixed b a (upper f) n
  ⟨(lo:Int)-bias n,(hi:Int)-bias n⟩

def eval (x : Box) (f : Nat → Box) (n : Nat) :=
  if valid x f n then run x f n else series x f 0 n

end Stage7C.Phase.Horner
