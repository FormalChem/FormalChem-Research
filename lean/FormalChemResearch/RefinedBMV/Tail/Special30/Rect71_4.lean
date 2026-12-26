module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan71_4 : ℕ → ℕ → Cut
  | 71,6 => ⟨32,2,2,false⟩
  | 71,7 => ⟨32,1,1,false⟩
  | 71,8 => ⟨32,1,1,false⟩
  | 72,6 => ⟨32,2,2,false⟩
  | 72,7 => ⟨32,2,2,false⟩
  | 72,8 => ⟨32,1,1,false⟩
  | 73,6 => ⟨32,2,2,false⟩
  | 73,7 => ⟨32,2,2,false⟩
  | 73,8 => ⟨32,1,1,false⟩
  | 74,6 => ⟨32,3,2,false⟩
  | 74,7 => ⟨32,2,2,false⟩
  | 74,8 => ⟨32,2,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect71_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 71 4 75 12 := by
  apply area_sound same (f := ⟨1043,107,1⟩) (plan := plan71_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
