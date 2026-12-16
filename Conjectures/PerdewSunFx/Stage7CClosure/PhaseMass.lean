import Stage7CClosure.PhaseArithmetic
import Stage7CClosure.TailData
import Lean.Elab.Term

namespace Stage7C.Phase.Mass
set_option exponentiation.threshold 1024

def inverse (w : Nat) :=
  expBall (mul (rat w 8) (circle.down 6))

def factor (w : Nat) := (div one (inverse w)).hi.toNat * 2^96

def gram (bs : List Block) (i j : Nat) :=
  total (fun k =>
    let b := block bs k
    Dyad.mul (factor b.freq) (total (fun l =>
      let r := row b l
      Dyad.mul (Dyad.mag r i) (Dyad.mag r j)) b.rows.length)) bs.length

def contact (i : Nat) :=
  total (fun k => Dyad.mul (gram blocksE (Dyad.here i k) 0) (Dyad.poly k)) 7

def terms (i j : Nat) :=
  total (fun k => total (fun l =>
    Dyad.mul (gram blocksE (Dyad.here i k) (Dyad.here j l)) (Dyad.poly (k+l))) 7) 7

def pos (bs : List Block) :=
  each (fun k => decide (0 < (inverse (block bs k).freq).lo)) bs.length

def pack (n : Nat) (f : Nat → Nat) : Nat :=
  total (fun j => Nat.shiftLeft (f j) (448*j)) n

open Lean Elab Term in
elab "massWord% " i:num : term => do
  let n := i.getNat
  let v := if n < 8 then pack 8 (terms n) else if n == 8 then pack 8 contact else
    pack 225 (fun j => gram blocksY (j/15) (j%15))
  return mkRawNatLit v

end Stage7C.Phase.Mass
