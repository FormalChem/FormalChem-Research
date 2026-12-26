module

public import FormalChemResearch.PerdewSunFx.Gather

public import FormalChemResearch.PerdewSunFx.ProfileLeaf

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

open Minorant
set_option exponentiation.threshold 15000000
set_option maxRecDepth 65536
set_option maxHeartbeats 0

@[expose] def bits : ℕ := 1792
@[expose] def Y : ℤ := 2^bits
@[expose] def X : ℤ := 2^(70*bits)

@[expose] def bin (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (n-k)*bin n k / (k+1)

@[expose] def rowPack (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.add (Nat.mul (read64 w (61-j)) (bin 61 (61-j)))
    (Nat.shiftLeft (rowPack w j) bits)

@[expose] def areaPack (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.add (Nat.mul (rowPack (w >>> (64*(62*(62-i)))) 62) (bin 62 (62-i)))
    (Nat.shiftLeft (areaPack w i) (bits*70))

@[expose] def packed (w : ℕ) : ℤ :=
  (areaPack w 63:ℤ) - 2^62*(1+X)^62*(1+Y)^61

@[expose] def stretch (p : ℕ) : ℤ :=
  let s := unpack p
  ((s.r:ℤ)-s.l)^5*10^36

@[expose] def quint (p : ℕ) (n d : ℤ) :=
  let s := unpack p
  let x := 10^9*n-s.l*d
  let y := s.r*d-10^9*n
  let a := s.poly
  a.c0*y^5+5*a.c1*x*y^4+10*a.c2*x^2*y^3+10*a.c3*x^3*y^2+
    5*a.c4*x^4*y+a.c5*x^5

@[expose] def charge (p q : ℕ) (n m d : ℤ) :=
  m^3*quint p n d*stretch q+n^3*quint q m d*stretch p

@[expose] def score (c : Cell) (v : Bool) (w p q : ℕ) :=
  let e := 1+X
  let f := 1+Y
  let a := (2^40+(c.r:ℤ))+(2^40+(c.t:ℤ))*X
  let b := (2^40-(c.r:ℤ))+(2^40-(c.t:ℤ))*X
  let u := (c.u:ℤ)+c.v*Y
  let s := if v then u else 2^40*f
  let d := if v then 2^40*f else u
  2*stretch p*stretch q*2^440*d^8*packed w +
    2^44*s*a*b*charge p q (a*s) (b*s) (2^40*e*d)*e^52*f^60

@[expose] def flags : ℕ := 2^(bits-1)*((2^(bits*4410)-1)/(2^bits-1))
@[expose] def clearSign (z : ℤ) := decide (0 ≤ z) && Nat.land z.toNat flags == 0

end Replay

end FormalChemResearch.PerdewSunFx.D128
