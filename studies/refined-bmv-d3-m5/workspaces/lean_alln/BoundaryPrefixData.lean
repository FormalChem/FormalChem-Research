import BoundaryRateTable

namespace RefinedBMV.AllNCubic
open BoundaryTable

/-- Each row is an integer polynomial in v=n-36. All subtractions inside the
rate retain their signed meaning when the rate table's bounds hold. -/
def rowVal (k v : Nat) (t : SparseTerm) : Nat :=
  let a := 63-t.pow.rate
  let c := a*36-3*t.pow.step
  (v+36)^t.pow.eps * (a*v+c)^k

def rowPart (pos : Bool) (k v : Nat) (xs : List SparseTerm) : Nat :=
  (xs.map fun t => (if pos then t.coeff else -t.coeff).toNat * rowVal k v t).sum

/-- Both evaluations at one give carry bounds for an entire Taylor order. -/
def prefixBase (k : Nat) :=
  1 <<< ((max (rowPart true k 1 rateTerms : Nat) (rowPart false k 1 rateTerms : Nat)).log2+1)

def compareDigits (B : Nat) : Nat → Nat → Nat → Bool
  | 0, _, b => b == 0
  | d+1, a, b => (b%B ≤ a%B) && compareDigits B d (a/B) (b/B)

def prefixRow (k : Nat) : Bool :=
  let B := prefixBase k
  let pos := rowPart true k B rateTerms
  let neg := rowPart false k B rateTerms

  compareDigits B (k+13) pos neg

theorem exhausted_negative_digits (B a b : Nat) : compareDigits B 0 a b = true ↔ b = 0 := by
  simp [compareDigits]

end RefinedBMV.AllNCubic
