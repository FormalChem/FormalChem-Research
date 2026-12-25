module

public import FormalChemResearch.Morse8GlobalMin.Full.Fixed

@[expose] public section


namespace Morse8

structure Region where
  r : Fixed
  x : Fixed
  t : Fixed

def Region.has (b : Region) (r x t : ℝ) := b.r.has r ∧ b.x.has x ∧ b.t.has t

def Region.left (b : Region) (axis : ℕ) (c : ℤ) : Region :=
  match axis with
  | 0 => { b with r := { b.r with hi := c } }
  | 1 => { b with x := { b.x with hi := c } }
  | _ => { b with t := { b.t with hi := c } }

def Region.right (b : Region) (axis : ℕ) (c : ℤ) : Region :=
  match axis with
  | 0 => { b with r := { b.r with lo := c } }
  | 1 => { b with x := { b.x with lo := c } }
  | _ => { b with t := { b.t with lo := c } }

abbrev Cut := BinaryTree (ℕ × ℤ)
def Cut.done : Cut := .nil
def Cut.cut (axis : ℕ) (value : ℤ) (l h : Cut) : Cut := .node (axis,value) l h

noncomputable def Cut.valid (check : Region → Bool) (b : Region) : Cut → Bool
  | .nil => check b
  | .node v l h => Cut.valid check (b.left v.1 v.2) l && Cut.valid check (b.right v.1 v.2) h

def Region.covered (b : Region) (check : Region → Bool) : Prop :=
  ∀ r x t, b.has r x t → ∃ d, check d = true ∧ d.has r x t

theorem Region.join {b : Region} {check : Region → Bool} (i : ℕ) (c : ℤ)
    (hl : (b.left i c).covered check) (hh : (b.right i c).covered check) :
    b.covered check := by
  rintro r x t ⟨hr,hx,ht⟩
  rcases i with _ | _ | i
  · exact (le_total r (fp c)).elim (fun h => hl r x t ⟨⟨hr.1,h⟩,hx,ht⟩)
      (fun h => hh r x t ⟨⟨h,hr.2⟩,hx,ht⟩)
  · exact (le_total x (fp c)).elim (fun h => hl r x t ⟨hr,⟨hx.1,h⟩,ht⟩)
      (fun h => hh r x t ⟨hr,⟨h,hx.2⟩,ht⟩)
  · exact (le_total t (fp c)).elim (fun h => hl r x t ⟨hr,hx,⟨ht.1,h⟩⟩)
      (fun h => hh r x t ⟨hr,hx,⟨h,ht.2⟩⟩)

theorem Cut.covers {b : Region} {check : Region → Bool} (w : Cut)
    (h : w.valid check b = true) : b.covered check := by
  induction w generalizing b with
  | nil => exact fun _ _ _ hx => ⟨b,h,hx⟩
  | node v l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact Region.join v.1 v.2 (il hl) (ir hr)

end Morse8
