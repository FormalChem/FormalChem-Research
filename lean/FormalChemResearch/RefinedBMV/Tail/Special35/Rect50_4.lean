module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan50_4 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect50_4 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 50 4 51 6 := by
  apply area_sound same (f := ⟨608,77,1⟩) (plan := plan50_4) (m := 1) (n := 2)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
