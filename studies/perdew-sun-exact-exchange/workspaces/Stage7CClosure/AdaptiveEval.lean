import Stage7CClosure.GeneralGrid
import Stage7CClosure.GeneralWeights

namespace Stage7C.Adaptive
open Signed Factored Full General

/-- Project one frequency before taking absolute values. The seven columns
are the coefficients of the Laguerre combination in ascending order. -/
def projectedE (s : Bool) (B : Block) (i k : Nat) :=
  isum (fun l => leftE s B (Dyad.here i l) * component (k%2) (coeffN l k)) 7

def matchE (code b : Nat) :=
  each (fun i => each (fun k =>
    let eq := fun s => unpack code s (7*i+k) == projectedE s (block blocksE b) i k
    eq false && eq true) 7) 8

def bandE (code : Nat) (x : Range) (s : Bool) (i : Nat) :=
  let z := (pVal i).mul (x.mul x)
  let v := horner z (fun k => point (unpack code s (7*i+k) * 2^12)) 0 7
  (v.mul (pPref i)).mul (decay z)

def bandY (b : Nat) (x : Range) (s : Bool) (j : Nat) :=
  let c := point (sumY' s (block blocksY b) j * 2^24)
  (c.mul (yPref j)).mul ((decay ((yVal j).mul x)).sub one)
where
  sumY' (s : Bool) (B : Block) (j : Nat) :=
    gram s B 0 (j+1) + isum (fun i => gram s B (i+1) (j+1)) 14

def budget (f : Nat → Bool → Nat → Range) (n m : Nat) :=
  total (fun b => (sum (f b false) n).radius + (sum (f b true) n).radius) m

def checkE (table : Nat → Nat) (l r k : Nat) :=
  decide (budget (fun b => bandE (table b) ⟨l,r⟩) 8 blocksE.length ≤ k*unit)

def checkY (l r k : Nat) :=
  decide (budget (fun b => bandY b ⟨l,r⟩) 14 blocksY.length ≤ k*l)

end Stage7C.Adaptive
