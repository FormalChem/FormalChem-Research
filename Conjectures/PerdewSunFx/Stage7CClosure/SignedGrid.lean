import Stage7CClosure.SignedCost
import Stage7CClosure.LocalPrice

namespace Stage7C.Signed
open Dyad

/-- Indices refer to checked time intervals of the same row. The flag
chooses between a shared estimate at zero and the local radial estimate. -/
abbrev Pieces := List (Nat × Nat × List (Nat × Bool))

structure Plan where
  spans : List Span
  code : Nat
  pieces : List Pieces

def time (ss : List Span) (g a b c d h q : Nat) : List (Nat × Bool) → List Bool
  | [] => [a == b]
  | (i,tight) :: more =>
    match ss[i]? with
    | none => [false]
    | some s => (s.a == a && rect s g c d h q tight) :: time ss g s.b b c d h q more

def grid (ss : List Span) (g a b lo hi q : Nat) : Pieces → List Bool
  | [] => [lo == hi]
  | (v,w,ts) :: ps => localPrice lo v w ::
    (time ss g a b lo v (limb w 120 0) q ts ++ grid ss g a b v hi q ps)

def cells (w : Plan) (g l r lo code : Nat) : List Cell → List Bool
  | [] => []
  | z :: zs =>
    let rest := cells w g l r z.hi (code >>> 144) zs
    let i := limb code 144 0
    if i == 0 then rest
    else grid w.spans g (l*2^97) (r*2^97) lo z.hi (z.negTop-z.err)
      (w.pieces[i-1]?.getD []) ++ rest

abbrev RowPlan := RefinedRow × Plan

def checks (p : RowPlan) :=
  cells p.2 p.1.2.gramBounds p.1.1.1.left p.1.1.1.right 0 p.2.code p.1.1.1.cells

def verified (p : RowPlan) := p.2.spans.all Span.check && (checks p).all id

theorem span_cons {s : Span} {ss : List Span} (h : s.check = true) (ht : ss.all Span.check = true) :
    (s::ss).all Span.check = true := by rw [List.all_cons,h,ht]; rfl

end Stage7C.Signed
