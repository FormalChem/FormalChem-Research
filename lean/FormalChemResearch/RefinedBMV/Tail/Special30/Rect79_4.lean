module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan79_4 : ℕ → ℕ → Cut
  | 79,6 => ⟨128,4,3,false⟩
  | 79,7 => ⟨128,4,3,false⟩
  | 79,8 => ⟨128,3,2,false⟩
  | 80,6 => ⟨128,7,5,false⟩
  | 80,7 => ⟨128,5,4,false⟩
  | 80,8 => ⟨128,4,3,false⟩
  | 81,6 => ⟨256,4,3,false⟩
  | 81,7 => ⟨128,7,5,false⟩
  | 81,8 => ⟨128,4,3,false⟩
  | 82,6 => ⟨0,1,1,false⟩
  | 82,7 => ⟨0,1,1,false⟩
  | 82,8 => ⟨0,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect79_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 79 4 83 12 := by
  apply area_sound same (f := ⟨1115,115,1⟩) (plan := plan79_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
