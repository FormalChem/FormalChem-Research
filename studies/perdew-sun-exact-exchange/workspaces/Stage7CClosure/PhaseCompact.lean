import Stage7CClosure.PhaseBankE
import Stage7CClosure.PhaseBankY
import Stage7CClosure.PhaseCheck

namespace Stage7C.Phase.Vector

structure Matrices where
  e : Nat × Nat
  y : Nat × Nat

def matrices (a : Box) : Matrices :=
  ⟨combine 57 blocksE storeE a, combine 15 blocksY storeY a⟩

def agrees (t : Box) (p : Matrices) :=
  let q := matrices t
  p.e.1 == q.e.1 && p.e.2 == q.e.2 && p.y.1 == q.y.1 && p.y.2 == q.y.2

/-- The fallback keeps the original total function on out-of-range indices. -/
def matrix (bs : List Block) (n : Nat) (t : Box) (p : Nat × Nat) (i j : Nat) :=
  if i < n ∧ j < n then entry n p i j else amplitude bs (waves bs t) i j

def restore (t : Box) (p : Matrices) : Frame :=
  let e := matrix blocksE 57 t p.e
  let y := matrix blocksY 15 t p.y
  let w := tab 14 (fun i => tab 14 (yPair y t i))
  let quot := tab 14 (fun i => tab 14 fun j => signedDiv (w i j) (ySep t i j))
  ⟨t, tab 8 (direct e), tab 8 (reverseCol e t), tab 8 (fun i => tab 8 (pair e t i)),
    tab 14 (fun i => (ySingle (screenRate i) (y (i+1) 0)).add (Signed.sum (quot i) 14)),
    tab 14 (fun j => (ySingle (mul (screenRate j) t) (y 0 (j+1))).sub
      (Signed.sum (fun i => quot i j) 14)),w⟩

open Lean Elab Term in
elab "matrices% " a:num b:num i:num : term => do
  let p := matrices (argT a.getNat b.getNat i.getNat)
  return mkApp2 (mkConst ``Matrices.mk) (toExpr p.e) (toExpr p.y)

end Stage7C.Phase.Vector
