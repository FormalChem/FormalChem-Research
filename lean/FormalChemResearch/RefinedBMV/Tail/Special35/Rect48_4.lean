module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan48_4 : ℕ → ℕ → Cut
  | 48,6 => ⟨32,5,4,false⟩
  | 48,7 => ⟨32,4,3,false⟩
  | 48,8 => ⟨32,2,2,false⟩
  | 49,6 => ⟨128,4,3,false⟩
  | 49,7 => ⟨32,5,4,false⟩
  | 49,8 => ⟨32,3,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect48_4 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 48 4 50 12 := by
  apply area_sound same (f := ⟨818,82,1⟩) (plan := plan48_4) (m := 2) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
