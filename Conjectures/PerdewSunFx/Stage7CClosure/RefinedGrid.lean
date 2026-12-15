import Stage7CClosure.RefinedEval
import Stage7CClosure.LocalPrice

namespace Stage7C.Dyad

/-- Each radial piece gives the next radial endpoint, its price word and
the successive time endpoints in units of 2⁻⁴³. -/
abbrev Pieces := List (Nat × Nat × List Nat)

structure Refinement where
  gramBounds : Nat
  code : Nat
  pieces : List Pieces

def timeCheck (g a b c d h q : Nat) : List Nat → Bool
  | [] => a == b
  | x :: xs =>
    decide (0 < a) && refined g a (x*2^309) c d h q && timeCheck g (x*2^309) b c d h q xs

def gridCheck (g a b lo hi q : Nat) : Pieces → Bool
  | [] => lo == hi
  | (v,w,xs) :: more =>
    localPrice lo v w &&
    timeCheck g a b (radial lo) (radial v) (limb w 120 0 * 2^232) q xs &&
    gridCheck g a b v hi q more

def refinedCell (w : Refinement) (a b lo code : Nat) (z : Cell) :=
  let q := (z.negTop-z.err)*2^252
  if code < 2^143 then
    localPrice lo z.hi code &&
      refined w.gramBounds a b (radial lo) (radial z.hi) (limb code 120 0 * 2^232) q
  else gridCheck w.gramBounds a b lo z.hi q (w.pieces[code-2^143]?.getD [])

def cellChecks (w : Refinement) (a b lo code : Nat) : List Cell → List Bool
  | [] => []
  | z :: zs =>
    let v := limb code 144 0
    let rest := cellChecks w a b z.hi (code >>> 144) zs
    if v == 0 then rest else refinedCell w a b lo v z :: rest

abbrev RefinedRow := (Strip × Nat) × Refinement

def rowChecks (p : RefinedRow) :=
  let a := p.1.1.left * 2^321
  let b := p.1.1.right * 2^321
  amplitudesOK a b p.2.gramBounds :: cellChecks p.2 a b 0 p.2.code p.1.1.cells

def refinedRow (p : RefinedRow) := (rowChecks p).all id

theorem combineChecks {l : List Bool} (n : Nat) (h : (l.take n).all id = true)
    (h' : (l.drop n).all id = true) : l.all id = true := by
  conv => lhs; arg 1; rw [← List.take_append_drop n l]
  exact concat h h'

theorem checks_sound {l : List RefinedRow} (h : (l.flatMap rowChecks).all id = true) :
    l.all refinedRow = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.all_append, Bool.and_eq_true] at h
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

end Stage7C.Dyad
