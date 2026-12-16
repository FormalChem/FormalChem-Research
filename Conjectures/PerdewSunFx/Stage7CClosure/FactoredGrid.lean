import Stage7CClosure.FactoredKernel

namespace Stage7C.Factored
open Dyad

structure Plan where
  table : Table
  code : Nat
  pieces : List (List Piece)

def leg (w : Table) (g a b c q : Nat) (p : Piece) :=
  let (r,h,idx,right,v,xs) := p
  let U := argU c r right
  valid v U && (products v 0 w.rows v.values &&
    (priced c r h idx right (slopeBound w v a b) &&
      (sweepT w v U h q (charge g a b c r) a b xs).all id))

theorem leg_ok {w : Table} {g a b c q r h idx : Nat} {right : Bool} {v : Cache} {xs : Times}
    (hv : valid v (argU c r right) = true) (hp : products v 0 w.rows v.values = true)
    (hl : priced c r h idx right (slopeBound w v a b) = true)
    (ht : (sweepT w v (argU c r right) h q (charge g a b c r) a b xs).all id = true) :
    leg w g a b c q (r,h,idx,right,v,xs) = true := by
  rw [leg,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨hv,hp,hl,ht⟩

def run (w : Table) (g a b c d q : Nat) : List Piece → List Bool
  | [] => [c == d]
  | p :: ps => leg w g a b c q p :: run w g a b p.1 d q ps

theorem step {h : Bool} {t : List Bool} (p : h = true) (q : t.all id = true) :
    (h :: t).all id = true := by rw [List.all_cons,q,p]; rfl

def cells (p : Plan) (g a b lo code : Nat) : List Cell → List Bool
  | [] => []
  | z :: zs =>
    let rest := cells p g a b z.hi (code >>> 144) zs
    let i := limb code 144 0
    if i == 0 then rest
    else run p.table g a b lo z.hi (z.negTop-z.err) (p.pieces[i-1]?.getD []) ++ rest

abbrev Row := RefinedRow × Plan
def checks (p : Row) :=
  let s := p.1.1.1
  cells p.2 p.1.2.gramBounds (s.left*2^97) (s.right*2^97) 0 p.2.code s.cells

def verified (p : Row) :=
  p.2.table.ok && safe p.2.table (p.1.1.1.left*2^97) (p.1.1.1.right*2^97) &&
    (checks p).all id

end Stage7C.Factored
