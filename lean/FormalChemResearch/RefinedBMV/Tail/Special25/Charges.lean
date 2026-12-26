module

public import FormalChemResearch.RefinedBMV.Tail.Charges
public import FormalChemResearch.RefinedBMV.Tail.Special25.Rect4_15
public import FormalChemResearch.RefinedBMV.Tail.Special25.Rect5_14
public import FormalChemResearch.RefinedBMV.Tail.Special25.Rect6_13
public import FormalChemResearch.RefinedBMV.Tail.Special25.Rect48_7
public import FormalChemResearch.RefinedBMV.Tail.Special25.Rect49_6
public import FormalChemResearch.RefinedBMV.Tail.Special25.Rect51_6

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special25
open Newton

def touched (i j : ℕ) : Bool :=
  decide (4 ≤ i ∧ i < 5 ∧ 15 ≤ j ∧ j < 20) ||
  decide (5 ≤ i ∧ i < 6 ∧ 14 ≤ j ∧ j < 19) ||
  decide (6 ≤ i ∧ i < 7 ∧ 13 ≤ j ∧ j < 18) ||
  decide (48 ≤ i ∧ i < 49 ∧ 7 ≤ j ∧ j < 8) ||
  decide (49 ≤ i ∧ i < 51 ∧ 6 ≤ j ∧ j < 8) ||
  decide (51 ≤ i ∧ i < 53 ∧ 6 ≤ j ∧ j < 8)

theorem allocated : funded touched (tailMoves (moves 2 5)) = true := by decide +kernel

theorem paid (i j : ℕ) (h : touched i j = true) : Interior rates11 panel25Y panel25 (tailMoves (moves 2 5)) i j := by
  simp only [touched,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact rect4_15 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect5_14 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect6_13 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect48_7 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect49_6 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect51_6 i h.1 h.2.1 j h.2.2.1 h.2.2.2

theorem inside (h : Outside rates11 panel25Y panel25 touched) :
    Inside rates11 panel25Y panel25 (tailMoves (moves 2 5)) :=
  remove_funded allocated paid h

end FormalChemResearch.RefinedBMV.Sweep.Special25
