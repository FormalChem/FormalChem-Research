import Stage8Universal.Core.IntegerDefs

namespace Stage8Universal.Core

/-- Evaluation of a signed integer polynomial, least significant coefficient first. -/
def horner (x : Int) : List Int → Int
  | [] => 0
  | c::cs => c + x * horner x cs

def digit (bits k : Nat) (z : Int) : Int :=
  let h : Int := 2^(bits*k)
  let b : Int := 2^bits
  ((z + h/2)/h + b/2) % b - b/2

def packedFactors (bits : Nat) : List Factor → List (Int × Int)
  | [] => []
  | f::fs =>
    let x : Int := 1 + 2^bits
    (f.weight, x^3 * horner x f.coeff) :: packedFactors bits fs

def gramLine (bits i : Nat) : List (Int × Int) → Int
  | [] => 0
  | (w,v)::vs => w * digit bits (i+3) v * v + gramLine bits i vs

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def gramEntry (bits i j : Nat) (lines : List Int) :=
  digit bits (j+3) (lines[i]?.getD 0) * (-2:Int)^(i+j)

/-- Laurent numerator at z, with a = (z+1)²/(4z), b = -(z-1)²/(4z). -/
def homogeneous (d bits n : Nat) (lines : List Int) (z : Int) : Nat → Int
  | 0 => 0
  | i+1 =>
    let j := n-i
    let rest := homogeneous d bits n lines z i
    let v := if i < d && j < d then
      gramEntry bits i j lines * (fac (n+3) / (fac i * fac j) : Nat) else 0
    (z+1)^2 * rest + v * (-((z-1)^2))^i

def momentPacked (d bits width : Nat) (lines : List Int) (n : Nat) : Int :=
  let z : Int := 2^width
  let r := 2*d+2-(n+4)
  homogeneous d bits n lines z (n+1) * (z+1)^4 * (z-1)^4 * 2^((width+3)*r)

def binom (n k : Nat) := fac n / (fac k * fac (n-k))

def shiftPacked (d bits width k : Nat) (lines : List Int) : Nat → Int
  | 0 => 0
  | n+1 =>
    let rest := shiftPacked d bits width k lines n
    if k ≤ n+4 then rest + momentPacked d bits width lines n * (binom (n+4) k : Int)
    else rest

def matrixEntry (d width wd j : Nat) (shifted : Int) :=
  let x := digit (2*width) (d+1+j) shifted
  (x * (if j = 0 then 1 else 2) * 2^56) / ((wd:Int)*10^44 * 2^(3*(2*d+2)))

def verifyColumn (d width wd : Nat) (s v : Int) : Nat → Bool
  | 0 => true
  | j+1 =>
    let x := v / 2^(64*(d+1-j)) % 2^64 - 2^63
    matrixEntry d width wd j s == x && verifyColumn d width wd s v j

def verifyColumns (d bits width wd : Nat) (lines : List Int) : Nat → List Int → Bool
  | _, [] => true
  | k, v :: vs =>
    verifyColumn d width wd (shiftPacked d bits width k lines (2*d-1)) v (d+2) &&
      verifyColumns d bits width wd lines (k+1) vs

end Stage8Universal.Core
