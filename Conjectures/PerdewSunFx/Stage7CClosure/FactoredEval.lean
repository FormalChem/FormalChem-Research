import Stage7CClosure.SignedCost
import Stage7CClosure.LocalPrice

namespace Stage7C.Factored
open Signed

/-- Paired lower and upper coefficients, in units of 2⁻⁹⁶.
Column i gives the coefficients of one radial basis function. -/
abbrev Coeff := Nat × Nat

structure Table where
  m : Nat
  r : Nat
  rows : List Coeff

def coeff (row : Coeff) (i j : Nat) : Range :=
  let factor := (2^32 * 64^j : Nat)
  Range.scale ⟨(limb row.1 112 i : Int) - 2^111, (limb row.2 112 i : Int) - 2^111⟩ factor

def weight (f : Family) (i n : Nat) :=
  total (fun b => ((unpack (f.table b) false i).natAbs +
    (unpack (f.table b) true i).natAbs) * f.freq b ^ n) f.blocks.length

def err (f : Family) (r n i : Nat) :=
  weight f i n * r^n * 2 * unit / (2^116 * unit^n * Dyad.factorialN n) + 1

def term (f : Family) (m r n i j : Nat) :=
  let v := Signed.moment f m i j
  let q := if j%4 < 2 then v else v.neg
  if j == 0 then q.inflate (err f r n i) else q

def inside (x y : Range) := decide (y.lo ≤ x.lo) && decide (x.hi ≤ y.hi)

def rowOK (m r n j : Nat) (row : Coeff) :=
  each (fun i => inside (term gaussian m r n i j) (coeff row i j)) 56 &&
  each (fun i => inside (term yukawa m r n i j) (coeff row (56+i) j)) 14

def verifyRows (m r n : Nat) : Nat → List Coeff → Bool
  | _, [] => true
  | j, x::xs => rowOK m r n j x && verifyRows m r n (j+1) xs

def Table.ok (w : Table) :=
  decide (w.m ≤ 3*unit) && decide (0 < w.rows.length) &&
    decide (2*89*w.r ≤ (w.rows.length+1)*unit) &&
    verifyRows w.m w.r w.rows.length 0 w.rows

theorem verified_cons {m r n j : Nat} {x : Coeff} {xs : List Coeff}
    (h : rowOK m r n j x = true) (g : verifyRows m r n (j+1) xs = true) :
    verifyRows m r n j (x::xs) = true := by rw [verifyRows,h,g]; rfl

end Stage7C.Factored
