import PerdewSunSchurPSD6Cert.M1IntExp
set_option autoImplicit false
namespace PerdewSunSchurPSD6Cert.Gate
open M1IntExp

def q : Nat := 1 <<< 160
def power (a b : Nat) := if 32*b ≤ a then 16 else 1

structure Point where
  num : Nat
  den : Nat
  u : Nat
  pl : Nat
  ph : Nat

def Point.zn (p : Point) := p.num*p.u*p.u
def Point.zd (p : Point) := p.den*q*q

def Point.valid (p : Point) : Bool :=
  Nat.blt 0 p.den && Nat.blt 0 p.num &&
  Nat.ble (p.pl*p.pl * Nat.pow (p.den*314159265358979323847) 3)
    (scale*scale * Nat.pow (p.num*100000000000000000000) 3) &&
  Nat.ble (scale*scale * Nat.pow (p.num*100000000000000000000) 3)
    (p.ph*p.ph * Nat.pow (p.den*314159265358979323846) 3) &&
  Nat.ble (up (scale*p.zn) (power p.zn p.zd*p.zd)) (factor*scale)

def decayLo (a b : Nat) :=
  let k := power a b
  Nat.pow (lower (up (scale*a) (k*b))) k

def decayHi (a b : Nat) :=
  let k := power a b
  Nat.pow (upper (scale*a/(k*b))) k

structure Entry where
  p : Point
  lo : Nat
  hi : Nat

def Entry.check (e : Entry) : Bool :=
  let a := e.p.zn
  let b := e.p.zd
  let k := power a b
  e.p.valid && Nat.beq e.lo (lower (up (scale*a) (k*b))) &&
    Nat.beq e.hi (upper (scale*a/(k*b))) &&
    Nat.ble (Nat.pow e.lo k) (Nat.pow e.hi k)

end PerdewSunSchurPSD6Cert.Gate
