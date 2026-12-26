module

public import FormalChemResearch.RefinedBMV.Tail.Charges
public import FormalChemResearch.RefinedBMV.Tail.Special20.Rect4_15
public import FormalChemResearch.RefinedBMV.Tail.Special20.Rect5_14
public import FormalChemResearch.RefinedBMV.Tail.Special20.Rect6_13
public import FormalChemResearch.RefinedBMV.Tail.Special20.Rect78_7
public import FormalChemResearch.RefinedBMV.Tail.Special20.Rect79_6
public import FormalChemResearch.RefinedBMV.Tail.Special20.Rect81_6

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special20
open Newton

def touched (i j : ℕ) : Bool :=
  decide (4 ≤ i ∧ i < 5 ∧ 15 ≤ j ∧ j < 19) ||
  decide (5 ≤ i ∧ i < 6 ∧ 14 ≤ j ∧ j < 18) ||
  decide (6 ≤ i ∧ i < 7 ∧ 13 ≤ j ∧ j < 17) ||
  decide (78 ≤ i ∧ i < 79 ∧ 7 ≤ j ∧ j < 8) ||
  decide (79 ≤ i ∧ i < 81 ∧ 6 ≤ j ∧ j < 8) ||
  decide (81 ≤ i ∧ i < 83 ∧ 6 ≤ j ∧ j < 8)

theorem allocated : funded touched (tailMoves (moves 2 0)) = true := by decide +kernel

theorem paid (i j : ℕ) (h : touched i j = true) : Interior rates6 panel20Y panel20 (tailMoves (moves 2 0)) i j := by
  simp only [touched,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact rect4_15 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect5_14 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect6_13 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect78_7 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect79_6 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect81_6 i h.1 h.2.1 j h.2.2.1 h.2.2.2

theorem inside (h : Outside rates6 panel20Y panel20 touched) :
    Inside rates6 panel20Y panel20 (tailMoves (moves 2 0)) :=
  remove_funded allocated paid h

end FormalChemResearch.RefinedBMV.Sweep.Special20
