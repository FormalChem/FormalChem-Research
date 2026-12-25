module

public import FormalChemResearch.Common.Dyadic

@[expose] public section
namespace FormalChemResearch.Common

structure Header where
  potential : String
  parameters : List ℚ
  particles : ℕ
  dimension : ℕ
  energyCeiling : ℚ
  separationSq : ℚ
  weakThresholdSq : ℚ
  stationary : Bool
  rootOrder : List String
  archiveVersion : String
  deriving DecidableEq

abbrev Box (n : ℕ) := Fin n → QInterval

variable {n : ℕ}

def Box.mem (x : Fin n → ℝ) (B : Box n) := ∀ i, (B i).mem (x i)

structure Split (B : Box n) where
  axis : Fin n
  cut : ℚ
  lower : (B axis).lo ≤ cut
  upper : cut ≤ (B axis).hi

namespace Split
variable {B : Box n} (s : Split B)

def left : Box n := Function.update B s.axis ⟨(B s.axis).lo, s.cut, s.lower⟩

def right : Box n := Function.update B s.axis ⟨s.cut, (B s.axis).hi, s.upper⟩

theorem cover {x : Fin n → ℝ} (hx : Box.mem x B) :
    Box.mem x s.left ∨ Box.mem x s.right := by
  rcases le_total (x s.axis) (s.cut : ℝ) with h | h
  · left
    intro i
    by_cases hi : i = s.axis
    · subst i
      rw [left, Function.update_self]
      exact ⟨(hx _).1, h⟩
    · rw [left, Function.update_of_ne hi]
      exact hx i
  · right
    intro i
    by_cases hi : i = s.axis
    · subst i
      rw [right, Function.update_self]
      exact ⟨h, (hx _).2⟩
    · rw [right, Function.update_of_ne hi]
      exact hx i

end Split

inductive LeafKind
  | dual | farkas | order | quadratic | interval
  deriving DecidableEq

/-- Children are indexed by the two computed half boxes. -/
inductive Tree (α : Type) : Box n → Type
  | pending {B} : Tree α B
  | leaf {B} (kind : LeafKind) (data : α) : Tree α B
  | branch {B} (s : Split B) (l : Tree α s.left) (r : Tree α s.right) : Tree α B

structure Root (n : ℕ) (α : Type) where
  name : String
  box : Box n
  tree : Tree α box

end FormalChemResearch.Common
