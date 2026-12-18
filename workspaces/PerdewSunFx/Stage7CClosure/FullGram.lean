import Stage7CClosure.FactoredEval

namespace Stage7C.Full
open Signed Factored

/-- Exact entries of the complex Gram matrix. The column is on the right. -/
def gram (imag : Bool) (b : Block) (i j : Nat) : Int :=
  isum (fun l =>
    let r := row b l
    if imag then re r i * im r j - im r i * re r j
    else re r i * re r j + im r i * im r j) b.rows.length

def leftE (s : Bool) (b : Block) (j : Nat) :=
  gram s b 0 j + isum (fun i => gram s b (Dyad.here i 0) j) 8

def projectE (s : Bool) (b : Block) (j : Nat) :=
  isum (fun l => leftE s b (Dyad.here j l) * (coeffN l 0 : Int)) 7

def projectY (s : Bool) (b : Block) (i : Nat) :=
  isum (fun j => gram s b i (j+1) * (↑(yN j) : Int)^2) 14

def matchE (x : Nat) (b : Nat) :=
  each (fun j =>
    let same := fun s => unpack x s j == projectE s (block blocksE b) j
    same false && same true) 8

def packedY (x y : Nat) (s : Bool) (i : Nat) := unpack x s i * 2^64 + unpack y s i

/-- Adjacent differences recover each original row. The last cumulative
coefficient corresponds to the contact at infinite screening rate. -/
def matchY (x y : Nat) (b : Nat) :=
  let B := block blocksY b
  let last := fun s => packedY x y s 14 == projectY s B 0
  last false && last true && each (fun i =>
    let same := fun s => packedY x y s i - packedY x y s (i+1) == projectY s B (i+1)
    same false && same true) 14

end Stage7C.Full
