import Stage7CClosure.FactoredGrid

namespace Stage7C.Factored
open Dyad

/-- Keep the large polynomial computations behind their individual proofs.
The assembly pass only compares integer coordinates and the original target. -/
structure Record (w : Table) (g a b : Nat) where
  lo : Nat
  q : Nat
  part : Piece
  ok : leg w g a b lo q part = true

def remember {w : Table} {g a b c q : Nat} {pc : Piece}
    (h : leg w g a b c q pc = true) : Record w g a b := ⟨c,q,pc,h⟩

abbrev Records (w : Table) (r : RefinedRow) (a b : Nat) :=
  List (List (Record w r.2.gramBounds a b))

def links {w : Table} {g a b : Nat} (c d q : Nat) : List (Record w g a b) → Bool
  | [] => c == d
  | x::xs => c == x.lo && q == x.q && links x.part.1 d q xs

def fitsCells {w : Table} {g a b : Nat} (ps : List (List (Record w g a b))) (lo code : Nat) :
    List Cell → Bool
  | [] => true
  | z::zs =>
    let i := limb code 144 0
    (i == 0 || links lo z.hi (z.negTop-z.err) (ps[i-1]?.getD [])) &&
      fitsCells ps z.hi (code >>> 144) zs

def pack (w : Table) (r : RefinedRow) (a b code : Nat) (ps : Records w r a b) : Row :=
  (r, ⟨w,code,ps.map fun xs => xs.map Record.part⟩)

theorem links_ok {w : Table} {g a b c d q : Nat} {xs : List (Record w g a b)}
    (h : links c d q xs = true) : (run w g a b c d q (xs.map Record.part)).all id = true := by
  induction xs generalizing c with
  | nil => simpa [links,run] using h
  | cons x xs ih =>
    simp only [links,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1.1,List.map_cons,run]
    exact step (h.1.2.symm ▸ x.ok) (ih h.2)

theorem fit_ok {w : Table} {g a b lo code : Nat} {ps : List (List (Record w g a b))}
    {cs : List Cell} {mask : Nat} (h : fitsCells ps lo code cs = true) :
    (cells ⟨w,mask,ps.map fun xs => xs.map Record.part⟩ g a b lo code cs).all id = true := by
  induction cs generalizing lo code with
  | nil => rfl
  | cons z zs ih =>
    simp only [fitsCells,Bool.and_eq_true,Bool.or_eq_true] at h
    rw [cells]
    split
    · exact ih h.2
    · rename_i hn
      rw [List.all_append,Bool.and_eq_true]
      refine ⟨?_,ih h.2⟩
      have e := links_ok (h.1.resolve_left hn)
      simp only [List.getElem?_map]
      cases hopt : ps[limb code 144 0 - 1]? <;> simp only [hopt,Option.getD,Option.map] at e ⊢ <;> exact e

theorem pack_ok {w : Table} {r : RefinedRow} {a b code : Nat} {ps : Records w r a b}
    (hw : w.ok = true) (ha : a = r.1.1.left*2^97) (hb : b = r.1.1.right*2^97) (hs : safe w a b = true)
    (hc : fitsCells ps 0 code r.1.1.cells = true) : verified (pack w r a b code ps) = true := by
  subst a b
  rw [verified,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨hw,hs⟩,fit_ok (mask := code) hc⟩

end Stage7C.Factored
