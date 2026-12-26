module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan67_4 : ℕ → ℕ → Cut
  | 67,6 => ⟨32,1,1,false⟩
  | 67,7 => ⟨32,1,1,false⟩
  | 67,8 => ⟨32,1,1,false⟩
  | 68,6 => ⟨32,1,1,false⟩
  | 68,7 => ⟨32,1,1,false⟩
  | 68,8 => ⟨32,1,1,false⟩
  | 69,6 => ⟨32,2,2,false⟩
  | 69,7 => ⟨32,1,1,false⟩
  | 69,8 => ⟨32,1,1,false⟩
  | 70,6 => ⟨32,2,2,false⟩
  | 70,7 => ⟨32,1,1,false⟩
  | 70,8 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect67_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 67 4 71 12 := by
  apply area_sound same (f := ⟨1007,103,1⟩) (plan := plan67_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
