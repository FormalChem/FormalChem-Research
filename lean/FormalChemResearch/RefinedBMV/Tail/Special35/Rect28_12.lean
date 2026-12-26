module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan28_12 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect28_12 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 28 12 33 28 := by
  apply area_sound same (f := ⟨644,81,1⟩) (plan := plan28_12) (m := 5) (n := 16)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
