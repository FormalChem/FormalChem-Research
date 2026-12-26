module

public import FormalChemResearch.Morse8GlobalMin.Quadratic
public import FormalChemResearch.Common.Replay

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open scoped BigOperators

/-! ### Replay forests of quadratic certificates on `Common.Certificate` trees -/

def boxEq {n : ℕ} (B C : Box n) : Prop :=
  ∀ i, (B i).lo = (C i).lo ∧ (B i).hi = (C i).hi

theorem boxEq_mem {n : ℕ} {B C : Box n} (h : boxEq B C) {x : Fin n → ℝ}
    (hx : Box.mem x B) : Box.mem x C := by
  intro i
  have hi := h i
  have hmem := hx i
  show (C i).lo ≤ x i ∧ x i ≤ (C i).hi
  rw [← hi.1, ← hi.2]
  exact hmem

def QuadLeafCheck (n : ℕ) : LeafCheck n (QuadCert n) :=
  fun B k data =>
    match k with
    | .quadratic => data.check && decide (∀ i, (B i).lo = (data.box i).lo ∧
        (B i).hi = (data.box i).hi)
    | _ => false

def QuadExcluded {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ c : QuadCert n, c.check = true ∧ (∀ i, (c.box i).mem (x i)) ∧ c.eval x ≤ 0

theorem quadLeafSound (n : ℕ) : LeafSound (QuadLeafCheck n) (QuadExcluded (n := n)) := by
  intro B k data h x hx
  cases k with
  | quadratic =>
      simp only [QuadLeafCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hcheck, hbox⟩ := h
      have hx' : ∀ i, (data.box i).mem (x i) := by
        intro i
        have hi := hbox i
        have hmem := hx i
        show (data.box i).lo ≤ x i ∧ x i ≤ (data.box i).hi
        rw [← hi.1, ← hi.2]
        exact hmem
      exact ⟨data, hcheck, hx', data.check_sound_eval hcheck x hx'⟩
  | dual => simp [QuadLeafCheck] at h
  | farkas => simp [QuadLeafCheck] at h
  | order => simp [QuadLeafCheck] at h
  | interval => simp [QuadLeafCheck] at h

theorem tree_excluded {n : ℕ} {B : Box n} {t : Tree (QuadCert n) B}
    (h : checkTree (QuadLeafCheck n) t = true) :
    ∀ x, Box.mem x B → QuadExcluded x :=
  checkTree_sound (quadLeafSound n) h

theorem forest_excluded {n : ℕ} {roots : List (Root n (QuadCert n))} {D : Set (Fin n → ℝ)}
    (checked : ∀ r ∈ roots, checkTree (QuadLeafCheck n) r.tree = true)
    (cover : ∀ x ∈ D, ∃ r ∈ roots, Box.mem x r.box) :
    ∀ x ∈ D, QuadExcluded x :=
  forest_sound (quadLeafSound n) checked cover

/-- A split node preserves exclusion when both children are checked. -/
theorem branch_excluded {n : ℕ} {B : Box n} (s : Split B) {l : Tree (QuadCert n) s.left}
    {rr : Tree (QuadCert n) s.right}
    (hl : checkTree (QuadLeafCheck n) l = true)
    (hr : checkTree (QuadLeafCheck n) rr = true) :
    ∀ x, Box.mem x B → QuadExcluded x := by
  intro x hx
  rcases s.cover hx with h | h
  · exact tree_excluded hl x h
  · exact tree_excluded hr x h

end FormalChemResearch.Morse8GlobalMin
