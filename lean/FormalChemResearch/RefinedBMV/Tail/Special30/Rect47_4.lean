module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan47_4 : ℕ → ℕ → Cut
  | 47,6 => ⟨32,1,1,false⟩
  | 47,7 => ⟨32,1,1,false⟩
  | 47,8 => ⟨1,5,4,false⟩
  | 48,6 => ⟨32,1,1,false⟩
  | 48,7 => ⟨32,1,1,false⟩
  | 48,8 => ⟨1,7,5,false⟩
  | 49,6 => ⟨32,1,1,false⟩
  | 49,7 => ⟨32,1,1,false⟩
  | 49,8 => ⟨1,7,5,false⟩
  | 50,6 => ⟨32,1,1,false⟩
  | 50,7 => ⟨32,1,1,false⟩
  | 50,8 => ⟨1,7,5,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect47_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 47 4 51 12 := by
  apply area_sound same (f := ⟨827,83,1⟩) (plan := plan47_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
