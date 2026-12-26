module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan50_7 : ℕ → ℕ → Cut
  | 50,7 => ⟨32,7,5,false⟩
  | 50,8 => ⟨32,3,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect50_7 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 50 7 51 12 := by
  apply area_sound same (f := ⟨827,83,1⟩) (plan := plan50_7) (m := 1) (n := 5)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
