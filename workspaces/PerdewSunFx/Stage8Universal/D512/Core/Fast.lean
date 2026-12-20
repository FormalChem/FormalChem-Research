import Stage8Universal.Core.Gram

namespace Stage8Universal.D512
open Core
set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- Direct list lookup with default zero. -/
def lineAt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k+1 => lineAt xs k

/-- Shift-add packing of a coefficient list, equal to x^3 * horner x cs at x = 1+2^bits. -/
def packedFast (bits : Nat) (cs : List Int) : Int :=
  let v := cs.reverse.foldl (fun (a : Int) (c : Int) => c + (a + (a <<< bits))) (0 : Int)
  v + 3 * (v <<< bits) + 3 * (v <<< (2*bits)) + (v <<< (3*bits))

def wPackedFactors (bits : Nat) : List Factor → List (Int × Int)
  | [] => []
  | f :: fs => (f.weight, packedFast bits f.coeff) :: wPackedFactors bits fs

def coefAt (n i : Nat) : Int :=
  (((n+1)*(n+2)*(n+3)) * binom n i : Nat)

def coefList (n : Nat) : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | f+1, i, c => c :: coefList n f (i+1) (c * (n - i : Int) / ((i + 1 : Nat) : Int))

def splitAt : Nat → List Int → List Int × List Int
  | _, [] => ([], [])
  | 0, xs => ([], xs)
  | k+1, x :: xs => let (l, r) := splitAt k xs; (x :: l, r)

def blocksOf (k : Nat) : Nat → List Int → List (List Int)
  | 0, _ => []
  | _+1, [] => []
  | f+1, xs =>
      let (b, r) := splitAt k xs
      b :: blocksOf k f r

def blockRun (d bits n : Nat) (lines : List Int) (A B : Int) :
    Nat → Nat → List Int → Int × Int → Int
  | _, 0, _, st => st.1
  | _, _, [], st => st.1
  | i, fuel+1, c :: cs, st =>
      let j := n - i
      let v := if i < d && j < d then digit bits (j+3) (lineAt lines i) * c else 0
      blockRun d bits n lines A B (i+1) fuel cs (A * st.1 + v * st.2, B * st.2)

def combineLoop (d bits n i0 : Nat) (lines : List Int) (A B : Int) :
    Nat → List (List Int) → Int → Int → Int
  | _, [], acc, _ => acc
  | off, b :: bs, acc, powA =>
      let m := b.length
      let s := off - m
      let sb := blockRun d bits n lines A B (i0 + s) m b (0, 1)
      combineLoop d bits n i0 lines A B s bs
        (sb * powA + B ^ m * acc) (powA * A ^ m)

/-- The homogeneous Laurent numerator, evaluated by active-range blocks. -/
def wHomogFast (d bits width K n : Nat) (lines : List Int) : Int :=
  let z : Int := (2:Int)^width
  let A : Int := (z+1)^2
  let B : Int := -((z-1)^2)
  let i0 := if n < d then 0 else n - d + 1
  let i1 := if n < d then n else d - 1
  let L := i1 - i0 + 1
  let cs := coefList n L i0 (coefAt n i0)
  let blks := (blocksOf K L cs).reverse
  combineLoop d bits n i0 lines A B L blks 0 1 * (A * B)^i0 * (-2:Int)^n

/-- Packed moment computed by the fast evaluator. -/
def wMomentFast (d bits width K n : Nat) (lines : List Int) : Int :=
  let z : Int := (2:Int)^width
  let r := 2*d+2-(n+4)
  wHomogFast d bits width K n lines * (z+1)^4 * (z-1)^4 * (2:Int)^((width+3)*r)

end Stage8Universal.D512
