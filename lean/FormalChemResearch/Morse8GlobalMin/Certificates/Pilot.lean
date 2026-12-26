module

public import FormalChemResearch.Morse8GlobalMin.Forest

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common

/-! ### Pilot quadratic certificate and split tree -/

def pilotRootBox : Box 1 := fun _ => ⟨0, 1, by norm_num⟩

def pilotCert (B : Box 1) : QuadCert 1 where
  constant := -1
  linear := fun _ => 1
  quad := fun _ _ => -1
  box := B

def pilotSplit : Split pilotRootBox where
  axis := 0
  cut := 1 / 2
  lower := by norm_num [pilotRootBox]
  upper := by norm_num [pilotRootBox]

theorem pilot_left_check : (pilotCert pilotSplit.left).check = true := by
  decide +kernel

theorem pilot_right_check : (pilotCert pilotSplit.right).check = true := by
  decide +kernel

def pilotTree : Tree (QuadCert 1) pilotRootBox :=
  .branch pilotSplit
    (.leaf .quadratic (pilotCert pilotSplit.left))
    (.leaf .quadratic (pilotCert pilotSplit.right))

theorem pilot_tree_check : checkTree (QuadLeafCheck 1) pilotTree = true := by
  unfold pilotTree
  simp only [checkTree, Bool.and_eq_true]
  constructor
  · simp only [QuadLeafCheck, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact pilot_left_check
    · intro i
      fin_cases i
      simp [pilotCert, pilotSplit, Split.left, pilotRootBox]
  · simp only [QuadLeafCheck, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact pilot_right_check
    · intro i
      fin_cases i
      simp [pilotCert, pilotSplit, Split.right, pilotRootBox]

theorem pilot_tree_sound : ∀ x, Box.mem x pilotRootBox → QuadExcluded x :=
  tree_excluded pilot_tree_check

def pilotRoot : Root 1 (QuadCert 1) where
  name := "pilot_quadratic_root"
  box := pilotRootBox
  tree := pilotTree

theorem pilot_root_check : checkTree (QuadLeafCheck 1) pilotRoot.tree = true :=
  pilot_tree_check

end FormalChemResearch.Morse8GlobalMin
