import Stage7CClosure.PhaseVector
import Lean.Elab.Term

namespace Stage7C.Phase.Vector
open Lean Elab Term

/-- Value generation only. The theorems for the two banks check both signed
coordinates of every block by kernel reduction of `packed`. -/
elab "gramWord% " n:num i:num : term => do
  let bs := if n.getNat == 57 then blocksE else blocksY
  let b := block bs (i.getNat / 2)
  return mkIntLit (packed n.getNat b (i.getNat % 2 == 1))

def validBlock (n : Nat) (bs : List Block) (w : Bank) (i : Nat) :=
  let b := block bs i
  (w i false == packed n b false) && (w i true == packed n b true)

end Stage7C.Phase.Vector
