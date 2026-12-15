set_option autoImplicit false
namespace PerdewSunSchurPSD6Cert.M1IntExp

def scale : Nat := 1208925819614629174706176
def steps : Nat := 40
def factor : Nat := 1099511627776

def up (a b : Nat) := (a+b-1)/b

def sqLo (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => let v := sqLo a n; v*v/scale

def sqHi (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => let v := sqHi a n; up (v*v) scale

def lower (k : Nat) := sqLo (scale - up k factor) steps
def upper (k : Nat) := sqHi (scale - k / factor + up (k*k) (scale*factor*factor)) steps

structure Anchor where
  num : Nat
  den : Nat
  lo : Nat
  hi : Nat

def Anchor.check (a : Anchor) : Bool :=
  Nat.blt 0 a.den &&
  Nat.ble (up (scale*a.num) a.den) (factor*scale) &&
  Nat.ble a.lo (lower (up (scale*a.num) a.den)) &&
  Nat.ble (upper (scale*a.num/a.den)) a.hi

end PerdewSunSchurPSD6Cert.M1IntExp
