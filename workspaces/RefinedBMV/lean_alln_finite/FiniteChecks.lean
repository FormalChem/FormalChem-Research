import FiniteArithmetic

namespace RefinedBMV.AllNCubicFinite

/-- Accumulate equal T exponents before multiplying by the packed T power. -/
def rows (c s t : Int) (k : Nat) (row : Int) : List Term → Int
  | [] => row*t^k
  | e::ts =>
    let a := e.weight*c^e.c*s^e.s
    if e.t == k then rows c s t k (row+a) ts
    else row*t^k + rows c s t e.t a ts

def Form.fast (c s t : Int) : Form → Int
  | .terms _ ts => rows c s t 0 0 ts
  | .add a b => a.fast c s t + b.fast c s t
  | .sub a b => a.fast c s t - b.fast c s t
  | .mul a b => a.fast c s t * b.fast c s t
  | .scale k a => k * a.fast c s t
  | .pow a n => (a.fast c s t)^n

def Form.checkZero (a : Form) : Bool :=
  let w := a.bound.log2+1
  let b : Int := (2:Nat)^(w+1)
  a.valid && a.fast 1 (1+b) (1+b+b^(a.deg+1)) == 0

def Form.checkSign (a : Form) : Bool :=
  let w := a.bound.log2+1
  let b : Int := (2:Nat)^(w+1)
  let r := a.deg+1
  a.valid && signedDigits w (a.deg*r+a.deg+1) (a.fast 1 (1+b) (1+b+b^r))

def linearGap (right : Bool) : Form :=
  if right then .terms 1 [⟨1,0,0,1⟩,⟨-1,0,1,0⟩]
  else .terms 1 [⟨1,0,0,1⟩,⟨-1,1,0,0⟩]

def diagonalDiff (n r : Nat) (right : Bool) : Form :=
  .sub (kernelForm n r (if right then .right else .left))
    (.mul (.pow (linearGap right) 2) (diagResidual n r right))

def z (n : Nat) := zForm (rootIndex n*n) (kernelForm n (rootIndex n) .full)
def h (n : Nat) := Form.mul (diagResidual n (rootIndex n) false) (diagResidual n (rootIndex n) true)
def reduced (n : Nat) := reducedP (rootIndex n*n) gapForm (h n)
def square (n : Nat) := Form.sub (.mul (.pow (z n) 2) (.pow (h n) 3)) (.pow (reduced n) 2)

def factorCheck (n : Nat) :=
  (diagonalDiff n (rootIndex n) false).checkZero &&
  (diagonalDiff n (rootIndex n) true).checkZero && (z n).checkSign

end RefinedBMV.AllNCubicFinite
