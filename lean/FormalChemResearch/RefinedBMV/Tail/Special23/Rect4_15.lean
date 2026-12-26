module

public import FormalChemResearch.RefinedBMV.Tail.Special23.Terms
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special23
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan4_15 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect4_15 : Area rates10 panel23Y panel23 (tailMoves (moves 2 3)) 4 15 5 19 := by
  apply sparse_area same (f := ⟨316,44,1⟩) (plan := plan4_15) (m := 1) (n := 4)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special23
