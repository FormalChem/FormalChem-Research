module

public import FormalChemResearch.RefinedBMV.Tail.Special31.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special31
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan4_30 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect4_30 : Area rates6 panel31Y panel31 (tailMoves (moves 3 1)) 4 30 7 39 := by
  apply area_sound same (f := ⟨514,66,1⟩) (plan := plan4_30) (m := 3) (n := 9)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special31
