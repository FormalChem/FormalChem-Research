module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan55_4 : ℕ → ℕ → Cut
  | 55,6 => ⟨32,1,1,false⟩
  | 55,7 => ⟨32,1,1,false⟩
  | 55,8 => ⟨32,1,1,false⟩
  | 56,6 => ⟨32,1,1,false⟩
  | 56,7 => ⟨32,1,1,false⟩
  | 56,8 => ⟨32,1,1,false⟩
  | 57,6 => ⟨32,1,1,false⟩
  | 57,7 => ⟨32,1,1,false⟩
  | 57,8 => ⟨32,1,1,false⟩
  | 58,6 => ⟨32,1,1,false⟩
  | 58,7 => ⟨32,1,1,false⟩
  | 58,8 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect55_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 55 4 59 12 := by
  apply area_sound same (f := ⟨899,91,1⟩) (plan := plan55_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
