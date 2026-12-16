import Stage7CClosure.PolynomialData

namespace Stage7C.Phase

def unit : Nat := 2^256

/-- Horner recurrence for exp(-x/2^24). The argument is measured in
units of 2^-256. All divisions round towards the smaller integer. -/
def descend (x z : Nat) : Nat → Nat
  | 0 => z
  | n+1 => descend x (Nat.sub unit (Nat.div (Nat.mul z x) (Nat.mul (n+1) (2^280)))) n

def squares (z : Nat) : Nat → Nat
  | 0 => z
  | n+1 => squares (Nat.shiftRight (Nat.mul z z) 256) n

def centre (x : Nat) := squares (descend x unit 15) 24

end Stage7C.Phase
