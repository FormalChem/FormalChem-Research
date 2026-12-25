module

public import FormalChemResearch.UniversalIonization.HeliumDianion.He4Leaf

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumDianion

inductive He4Tree where
  | leaf (cert : He4Leaf)
  | split (axis : Fin 4) (lower upper : He4Tree)

def checkHe4Tree (box : He4Box) : He4Tree → Bool
  | .leaf cert => checkHe4Leaf box cert
  | .split axis lower upper =>
    checkHe4Tree (box.child axis false) lower && checkHe4Tree (box.child axis true) upper

theorem checkHe4Tree_sound (tree : He4Tree) (box : He4Box) (x : He4Config)
    (hmono : Monotone (he4Radius x)) (hx : Function.Injective x)
    (hbox : box.Mem (he4Radius x)) (h : checkHe4Tree box tree = true) :
    25 ≤ he4SortedPotential x := by
  induction tree generalizing box with
  | leaf cert => exact checkHe4Leaf_sound box cert x hbox hmono hx h
  | split axis lower upper ihL ihU =>
    obtain ⟨hL,hU⟩ := Bool.and_eq_true_iff.mp h
    rcases he4Box_child_cover box axis (he4Radius x) hmono hbox with hl | hu
    · exact ihL _ hl hL
    · exact ihU _ hu hU

theorem he4_geometry_of_check (tree : He4Tree) (h : checkHe4Tree He4Box.root tree = true)
    (x : He4Config) (hx : Function.Injective x) :
    25 ≤ he4GeomPotential x := by
  rw [he4GeomPotential_sort]
  let e := Tuple.sort (he4Radius x)
  let y := x ∘ e
  change 25 ≤ he4SortedPotential y
  have hmono : Monotone (he4Radius y) := Tuple.monotone_sort (he4Radius x)
  have hy : Function.Injective y := hx.comp e.injective
  by_cases hmax : 400 < he4Radius y 3
  · exact he4_geometry_tail y hmono hy hmax
  · refine checkHe4Tree_sound tree He4Box.root y hmono hy ?_ h
    intro i
    exact ⟨by simp [He4Box.root, he4Radius],
      by simpa [He4Box.root] using
        (hmono (show i ≤ 3 by omega)).trans (le_of_not_gt hmax)⟩

end AtomicIonization.HeliumDianion
