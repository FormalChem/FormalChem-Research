module

public import FormalChemResearch.RefinedBMV.Tail.Charges
public import FormalChemResearch.RefinedBMV.Tail.Special23.Rect4_15
public import FormalChemResearch.RefinedBMV.Tail.Special23.Rect5_14
public import FormalChemResearch.RefinedBMV.Tail.Special23.Rect6_13
public import FormalChemResearch.RefinedBMV.Tail.Special23.Rect63_7
public import FormalChemResearch.RefinedBMV.Tail.Special23.Rect64_6
public import FormalChemResearch.RefinedBMV.Tail.Special23.Rect66_6

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special23
open Newton

def touched (i j : ℕ) : Bool :=
  decide (4 ≤ i ∧ i < 5 ∧ 15 ≤ j ∧ j < 19) ||
  decide (5 ≤ i ∧ i < 6 ∧ 14 ≤ j ∧ j < 18) ||
  decide (6 ≤ i ∧ i < 7 ∧ 13 ≤ j ∧ j < 17) ||
  decide (63 ≤ i ∧ i < 64 ∧ 7 ≤ j ∧ j < 8) ||
  decide (64 ≤ i ∧ i < 66 ∧ 6 ≤ j ∧ j < 8) ||
  decide (66 ≤ i ∧ i < 68 ∧ 6 ≤ j ∧ j < 8)

theorem allocated : funded touched (tailMoves (moves 2 3)) = true := by decide +kernel

theorem paid (i j : ℕ) (h : touched i j = true) : Interior rates10 panel23Y panel23 (tailMoves (moves 2 3)) i j := by
  simp only [touched,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact rect4_15 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect5_14 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect6_13 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect63_7 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect64_6 i h.1 h.2.1 j h.2.2.1 h.2.2.2
  · exact rect66_6 i h.1 h.2.1 j h.2.2.1 h.2.2.2

theorem inside (h : Outside rates10 panel23Y panel23 touched) :
    Inside rates10 panel23Y panel23 (tailMoves (moves 2 3)) :=
  remove_funded allocated paid h

end FormalChemResearch.RefinedBMV.Sweep.Special23
