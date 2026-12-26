module

public import FormalChemResearch.RefinedBMV.Tail.Special25.Terms8
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special25
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan5_14 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect5_14 : Area rates11 panel25Y panel25 (tailMoves (moves 2 5)) 5 14 6 19 := by
  apply sparse_area same (f := ⟨325,45,1⟩) (plan := plan5_14) (m := 1) (n := 5)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special25
