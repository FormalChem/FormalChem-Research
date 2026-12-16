import Stage7CClosure.SignedInterval

namespace Stage7C.Signed

def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => isum f n + f n

def component (bit x : Nat) : Int := if bit == 0 then x else -(x:Int)
def re (r : Row) (j : Nat) := component (limb r.negRe 1 j) (r.x j)
def im (r : Row) (j : Nat) := component (limb r.negIm 1 j) (r.y j)

/-- Exact real and imaginary parts of the contact column of V* V. -/
def contact (imag : Bool) (b : Block) (j : Nat) : Int :=
  isum (fun l =>
    let r := row b l
    if imag then re r j * im r 0 - im r j * re r 0
    else re r j * re r 0 + im r j * im r 0) b.rows.length

def monomial (imag : Bool) (b : Block) (i j : Nat) : Int :=
  isum (fun k => contact imag b (Dyad.here i k) *
    (component (j%2) (coeffN k j))) 7

/-- One 288-bit limb stores a Gaussian monomial or Yukawa amplitude
in units of 2⁻¹¹⁶. The two signed components use offset binary. -/
def unpack (v : Nat) (imag : Bool) (i : Nat) : Int :=
  (limb v 144 (2*i + if imag then 1 else 0) : Int) - 2^143

def verifyE (table : Nat → Nat) (b : Nat) :=
  each (fun i => each (fun j =>
    let check := fun s => unpack (table b) s (7*i+j) ==
      monomial s (block blocksE b) i j
    check false && check true) 7) 8

def verifyY (table : Nat → Nat) (b : Nat) :=
  each (fun i =>
    let check := fun s => unpack (table b) s i ==
      contact s (block blocksY b) (i+1) * 4096
    check false && check true) 14

end Stage7C.Signed
