import Stage7CClosure.SignedInterval
namespace Stage7C.Signed

/-- The same polynomial bounds apply throughout this time interval.
Each upper coefficient is signed, in units of 2⁻⁹⁶. -/
structure Span where
  a : Nat
  b : Nat
  data : Nat

def Span.top (s : Span) (i : Nat) : Int :=
  ((limb s.data 112 i : Int) - 2^111) * 2^32

end Stage7C.Signed
