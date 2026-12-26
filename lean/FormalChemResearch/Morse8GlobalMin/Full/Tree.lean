module

public import FormalChemResearch.Morse8GlobalMin.Full.Shell

@[expose] public section


/-! Replay contracts. The interval checker discharges its own leaf bounds.
For projected cells the floor and branch tests are computable, while the
support transport and the moment dual are separate proof obligations. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition

abbrev Box := Pair → ℚ × ℚ

def inside (b : Box) (X : Shape) : Prop := ∀ p ∈ unorderedPairs 8,
  (b p).1 ≤ morseDistance X p.1 p.2 ∧ morseDistance X p.1 p.2 ≤ (b p).2

def narrow (b : Box) (e : Pair) (v : ℚ) (left : Bool) : Box :=
  fun p => if e = p then
    if left then ((b p).1, min v (b p).2) else (max v (b p).1, (b p).2)
  else b p

theorem split_covers (b : Box) (e : Pair) (v : ℚ) (X : Shape) (h : inside b X) :
    inside (narrow b e v true) X ∨ inside (narrow b e v false) X := by
  rcases le_total (morseDistance X e.1 e.2) (v:ℝ) with l | r
  · left
    intro p hp
    by_cases he : e = p
    · subst p
      simpa [narrow] using And.intro (h e hp).1 (And.intro l (h e hp).2)
    · simpa [narrow,he] using h p hp
  · right
    intro p hp
    by_cases he : e = p
    · subst p
      simpa [narrow] using And.intro (And.intro r (h e hp).1) (h e hp).2
    · simpa [narrow,he] using h p hp

noncomputable def boxFloor (b : Box) : ℚ :=
  ∑ p ∈ unorderedPairs 8, (pairRange 10 (b p).1 (b p).2).1

def inRange (b : Box) : Bool :=
  decide (∀ p ∈ unorderedPairs 8, |3*(1-(b p).1)| ≤ 8 ∧ |3*(1-(b p).2)| ≤ 8)

theorem boxFloor_sound (b : Box) (h : inRange b = true) (X : Shape) (hX : inside b X) :
    (boxFloor b : ℝ) ≤ E X := by
  have hr := of_decide_eq_true h
  unfold boxFloor
  rw [Rat.cast_sum]
  exact Finset.sum_le_sum fun p hp =>
    (pairRange_sound 10 _ _ (hr p hp).1 (hr p hp).2 _ (hX p hp)).1

abbrev RadiusTree := BinaryTree (Pair × ℚ)

noncomputable def TreeOK : RadiusTree → Box → Bool
  | .nil, b => inRange b && decide (target < boxFloor b)
  | .node (e,c) l r, b => TreeOK l (narrow b e c true) && TreeOK r (narrow b e c false)

theorem tree_sound (t : RadiusTree) (b : Box) (ok : TreeOK t b = true) :
    ∀ X, inside b X → (target:ℝ) < E X := by
  induction t generalizing b with
  | nil =>
    obtain ⟨h,r⟩ := Bool.and_eq_true_iff.mp ok
    exact fun X hx => lt_of_lt_of_le ((Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true r))
      (boxFloor_sound b h X hx)
  | node v l r il ir =>
    obtain ⟨e,c⟩ := v
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    intro X hx
    exact (split_covers b e c X hx).elim (il _ hl X) (ir _ hr X)

/-- A projected split packs the edge index in five low bits and the
squared-distance cut, in units of 2⁻⁶⁴, in the high bits. -/
structure Pivot where
  word : ℕ
  lo : ℚ
  hi : ℚ
  floor : ℚ
  deriving DecidableEq

abbrev Projected := BinaryTree (Pivot ⊕ (ℤ × ℕ))

def Projected.lower (n : ℤ) (d : ℕ) : Projected := .node (.inr (n,d)) .nil .nil
def Projected.branch (a : Pivot) (l r : Projected) : Projected := .node (.inl a) l r

def cut (word : ℕ) : ℚ := (word / 32 : ℕ) / (2^64 : ℚ)

def Pivot.valid (a : Pivot) : Bool :=
  decide (a.word % 32 < 28 ∧ 0 < a.word / 32 ∧ a.lo < cut a.word ∧ cut a.word < a.hi ∧
    a.floor ≤ target)

noncomputable def Projected.check : Projected → Bool
  | .nil => true
  | .node (.inr (n,d)) l r =>
    decide (l = .nil ∧ r = .nil ∧ 0 < d ∧ target < (n:ℚ)/d)
  | .node (.inl a) l r => a.valid && Projected.check l && Projected.check r

/-- At a maximum split the representative for the right child can change.
The child must be in the certified domain and preserve the objective. -/
structure Cells where
  domain : ℕ → Shape → Prop
  coordinate : ℕ → ℕ → Shape → ℝ

def transports (C : Cells) (i j : ℕ) (P : Shape → Prop) : Prop :=
  ∀ X, C.domain i X → P X → ∃ Y, C.domain j Y ∧ E Y = E X

noncomputable def Projected.support (C : Cells) : Projected → ℕ → Prop
  | .nil, i => ∀ X, C.domain i X → False
  | .node (.inr (n,d)) _ _, i => ∀ X, C.domain i X → (((n:ℚ)/d : ℚ):ℝ) ≤ E X
  | .node (.inl w) l r, i =>
      transports C i (2*i+1) (fun X => C.coordinate i (w.word%32) X ≤ cut w.word) ∧
      transports C i (2*i+2) (fun X => (cut w.word:ℝ) ≤ C.coordinate i (w.word%32) X) ∧
      Projected.support C l (2*i+1) ∧ Projected.support C r (2*i+2)

theorem projected_sound (t : Projected) (ok : t.check = true) (C : Cells)
    (i : ℕ) (h : t.support C i) (X : Shape) (hx : C.domain i X) :
    (target:ℝ) < E X := by
  induction t generalizing i X with
  | nil => exact (h X hx).elim
  | node v l r il ir =>
    rcases v with w | ⟨n,d⟩
    · simp only [Projected.check, Bool.and_eq_true] at ok
      obtain ⟨hl,hr,sl,sr⟩ := h
      rcases le_total (C.coordinate i (w.word%32) X) (cut w.word:ℝ) with left | right
      · obtain ⟨Y,hy,he⟩ := hl X hx left
        rw [← he]
        exact il ok.1.2 _ sl Y hy
      · obtain ⟨Y,hy,he⟩ := hr X hx right
        rw [← he]
        exact ir ok.2 _ sr Y hy
    · simp only [Projected.check, decide_eq_true_eq] at ok
      exact lt_of_lt_of_le ((Rat.cast_lt (K := ℝ)).mpr ok.2.2.2) (h X hx)

end Morse8
