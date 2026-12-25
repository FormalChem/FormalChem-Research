module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Leaf

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

inductive Li5Tree where
  | leaf (w : Li5Leaf)
  | split (axis : Index) (cut : ℚ) (lower upper : Li5Tree)

def checkLi5TreeAt (box : Li5Box) : Li5Tree → Bool
  | .leaf w => checkLi5Leaf box w
  | .split i cut l u =>
    decide (box.lo i < cut ∧ cut < box.hi i) &&
      checkLi5TreeAt (box.child i cut false) l && checkLi5TreeAt (box.child i cut true) u

def checkLi5Tree := checkLi5TreeAt Li5Box.root

private theorem tree_sound (tree : Li5Tree) (box : Li5Box) (r : Index → ℝ)
    (hm : Monotone r) (hr : box.Mem r) (ok : checkLi5TreeAt box tree = true) :
    FibreBound r (77/2) := by
  induction tree generalizing box with
  | leaf w => exact ⟨w.field,checkLi5Leaf_sound box w r hr hm ok⟩
  | split i c l u il iu =>
    simp only [checkLi5TreeAt,Bool.and_eq_true] at ok
    rcases li5Box_child_cover box i c r hm hr with hl|hu
    · exact il _ hl ok.1.2
    · exact iu _ hu ok.2

theorem checkLi5Tree_sound (tree : Li5Tree) (ok : checkLi5Tree tree = true)
    (r : Index → ℝ) (hm : Monotone r) (h0 : ∀ i, 0 ≤ r i) : FibreBound r (77/2) := by
  by_cases h : r 4 ≤ 700
  · apply tree_sound tree Li5Box.root r hm _ ok
    exact fun i => ⟨by simpa [Li5Box.root] using h0 i,
      by simpa [Li5Box.root] using (hm (show i ≤ 4 by omega)).trans h⟩
  · let f : BartaField := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩
    refine ⟨f, ?_, ?_⟩
    · intro i
      simp [f]
      positivity
    · intro x n hx hinj _ _
      subst r
      have tail := li5_geometry_tail x hm hinj (le_of_not_ge h)
      simpa [bartaPotential, f, BartaField.constant, BartaField.gamma, BartaField.K, li5Pairs]
        using tail.2.trans tail.1

end AtomicIonization.LithiumDianion
