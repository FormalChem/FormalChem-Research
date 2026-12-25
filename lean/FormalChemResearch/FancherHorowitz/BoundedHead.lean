module

public import FormalChemResearch.FancherHorowitz.BinaryCuts

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Chemlib.Foundations.MatrixTree
open scoped Classical

def binary {V : Type} (S : Finset V) (a : V) : ℝ := if a ∈ S then 1 else 0

def Pure {V E : Type} (G : Graph V E) (S : Finset V) :=
  ∀ e, (G.tail e ∈ S ↔ G.head e ∉ S)

def SplitData {V E : Type} (G : Graph V E) :=
  ∀ d : E → ℝ, ∃ t h : V → ℝ, ∀ e, d e = t (G.tail e) + h (G.head e)

def MixedAt (k : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (S : Finset V),
    S.card = k → S.Nonempty → (∃ a, a ∉ S) → Strong G → Pure G S →
      ∀ d, Mixed G (fun F : Family G => gap G (binary S) d (factors F.val d))

def BoundedHead (k n : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (S : Finset V),
    S.card = k → S.Nonempty → (∃ a, a ∉ S) → Strong G → Pure G S →
    Fintype.card V ≤ n → SplitData G →
      ∀ h : V → ℝ, Mixed G (fun F : Family G =>
        gap G (binary S) (h ∘ G.head) (factors F.val (h ∘ G.head)))

theorem all_sides (k : ℕ) : MixedAt k := by
  intro V E _ _ G S _ hn _ hs hp d
  have : Nonempty V := ⟨hn.choose⟩
  have hl (e : E) : G.tail e ≠ G.head e := by
    intro h
    have he := hp e
    rw [h] at he
    tauto
  apply binary_cuts G hs hl
  intro a
  unfold binary
  split <;> simp

/-- The unrestricted cut theorem also gives the converse without any
size restriction. The specialization below uses the monograph's bound. -/
theorem bounded_head (k : ℕ) : MixedAt k ↔ BoundedHead k (4*k-3) := by
  constructor
  · intro h V E _ _ G S hk hn hr hs hp _ _ b
    exact h G S hk hn hr hs hp (b ∘ G.head)
  exact fun _ => all_sides k

theorem cut_count {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] :
    ((univ : Finset (Finset V)).erase ∅ |>.erase univ).card = 2 ^ Fintype.card V - 2 := by
  have h : (univ : Finset V) ∈ (univ : Finset (Finset V)).erase ∅ := by simp [univ_nonempty.ne_empty]
  rw [card_erase_of_mem h, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_finset, Nat.sub_sub]

end FormalChemResearch.FancherHorowitz
