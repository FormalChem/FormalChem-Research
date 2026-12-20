import Init

namespace Stage8Universal.Core.Contraction

/-- The second component holds the correction for centering the input
    coefficients. The right operand has its coefficient order reversed. -/
abbrev Row := Nat × Nat

def middle (width n x y : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul x y) (width*(n-1))) (2^width-1)

def entry (width n shift : Nat) (x p y q : Nat) :=
  let z := middle width n x y
  Nat.shiftRight ((z + 2^(shift+63)) - (p+q)) shift

def product (width n shift x p : Nat) : List Row → Nat
  | [] => 0
  | (y,q) :: ys =>
    Nat.add (entry width n shift x p y q) (Nat.shiftLeft (product width n shift x p ys) 64)

def check (width n shift : Nat) (ys : List Row) : List Row → List Nat → Bool
  | [], [] => true
  | (x,p) :: xs, g :: gs =>
    product width n shift x p ys == g && check width n shift ys xs gs
  | _, _ => false

theorem check_iff (w n s : Nat) (ys xs : List Row) (gs : List Nat) :
    check w n s ys xs gs = true ↔
      xs.map (fun x => product w n s x.1 x.2 ys) = gs := by
  induction xs generalizing gs with
  | nil => cases gs <;> simp [check]
  | cons x xs ih =>
    obtain ⟨x,p⟩ := x
    cases gs <;> simp [check, ih]

end Stage8Universal.Core.Contraction
