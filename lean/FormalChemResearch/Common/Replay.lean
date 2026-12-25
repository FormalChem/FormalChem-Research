module

public import FormalChemResearch.Common.Certificate

@[expose] public section
namespace FormalChemResearch.Common

variable {n : ℕ} {α : Type} {B : Box n}

abbrev LeafCheck (n : ℕ) (α : Type) := Box n → LeafKind → α → Bool

def checkTree (check : LeafCheck n α) : {B : Box n} → Tree α B → Bool
  | _, .pending => false
  | B, .leaf k data => check B k data
  | _, .branch _ l r => checkTree check l && checkTree check r

def NoOpenLeaves (t : Tree α B) : Prop := checkTree (fun _ _ _ => true) t = true

variable {check : LeafCheck n α} {P : (Fin n → ℝ) → Prop}

theorem noOpenLeaves {t : Tree α B} (h : checkTree check t = true) : NoOpenLeaves t := by
  unfold NoOpenLeaves
  induction t with
  | pending => contradiction
  | leaf => rfl
  | branch _ _ _ ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at h ⊢
    exact ⟨ihl h.1, ihr h.2⟩

def LeafSound (check : LeafCheck n α) (P : (Fin n → ℝ) → Prop) :=
  ∀ B k data, check B k data = true → ∀ x, Box.mem x B → P x

theorem checkTree_sound (sound : LeafSound check P) {t : Tree α B}
    (h : checkTree check t = true) (x : Fin n → ℝ) (hx : Box.mem x B) : P x := by
  induction t with
  | pending => contradiction
  | leaf k data => exact sound _ k data h x hx
  | branch s _ _ ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at h
    exact (s.cover hx).elim (ihl h.1) (ihr h.2)

def checkForest (expected actual : Header) (check : LeafCheck n α) (roots : List (Root n α)) :=
  decide (actual = expected ∧ roots.map Root.name = expected.rootOrder ∧
    expected.rootOrder.Nodup) && roots.all fun r => checkTree check r.tree

theorem forest_sound {roots : List (Root n α)} {D : Set (Fin n → ℝ)}
    (sound : LeafSound check P)
    (checked : ∀ r ∈ roots, checkTree check r.tree = true)
    (cover : ∀ x ∈ D, ∃ r ∈ roots, Box.mem x r.box) : ∀ x ∈ D, P x := by
  intro x hx
  obtain ⟨r, hr, hb⟩ := cover x hx
  exact checkTree_sound sound (checked r hr) x hb

theorem checkForest_sound {roots : List (Root n α)} {D : Set (Fin n → ℝ)}
    {expected actual : Header} (sound : LeafSound check P)
    (checked : checkForest expected actual check roots = true)
    (cover : ∀ x ∈ D, ∃ r ∈ roots, Box.mem x r.box) :
    actual = expected ∧ roots.map Root.name = expected.rootOrder ∧
      expected.rootOrder.Nodup ∧ ∀ x ∈ D, P x := by
  simp only [checkForest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  exact ⟨checked.1.1, checked.1.2.1, checked.1.2.2, forest_sound sound checked.2 cover⟩

end FormalChemResearch.Common
