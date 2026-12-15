import PerdewSunSchurPSD6Cert.M1IntExp
set_option autoImplicit false
namespace PerdewSunSchurPSD6Cert.M1IntJet

structure Row where
  coeff : List Int
  den : Nat
  lo : Int

def homogeneous (a b : Nat) : List Int → Int
  | [] => 0
  | c::cs => c * Int.ofNat (Nat.pow b cs.length) + Int.ofNat a * homogeneous a b cs

def checkRow (a b : Nat) (r : Row) :=
  let v := Int.ofNat M1IntExp.scale * homogeneous a b r.coeff
  let d := Int.ofNat (r.den * Nat.pow b (r.coeff.length - 1))
  Nat.blt 0 b && Nat.blt 0 r.den && decide (r.lo * d ≤ v) &&
    decide (v ≤ (r.lo+1)*d)

def check (a b n : Nat) (rs : List Row) :=
  Nat.beq rs.length n && rs.all (checkRow a b)

end PerdewSunSchurPSD6Cert.M1IntJet
