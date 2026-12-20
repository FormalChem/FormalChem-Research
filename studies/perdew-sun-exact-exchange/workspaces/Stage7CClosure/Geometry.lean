import Init

namespace Stage7C

/-- Units are 2⁻³¹ in t, 2⁻¹⁷ in u, and 2⁻¹⁰⁰ in the residual.
The unsigned field negTop represents the negative constant polynomial. -/
structure Strip where
  left : Nat
  right : Nat
  cutoff : Nat
  count : Nat
  ends : Nat
  tops : Nat
  errors : Nat

def limb (v w i : Nat) : Nat := (v >>> (i * w)) % (2 ^ w)

structure Cell where
  hi : Nat
  negTop : Nat
  err : Nat

def Strip.cells (s : Strip) : List Cell :=
  (List.range s.count).map fun i =>
    ⟨limb s.ends 40 i, limb s.tops 112 i, limb s.errors 112 i⟩

def tiles (stop start : Nat) : List Cell → Bool
  | [] => start == stop
  | x :: xs => decide (start < x.hi) && decide (x.err < x.negTop) && tiles stop x.hi xs

def Strip.valid (s : Strip) : Bool :=
  decide (s.left < s.right) && decide (0 < s.cutoff) && tiles (s.cutoff * 2^17) 0 s.cells

theorem concat {α : Type} {p : α → Bool} {l r : List α}
    (hl : l.all p = true) (hr : r.all p = true) : (l ++ r).all p = true := by
  simp [List.all_append, hl, hr]

end Stage7C
