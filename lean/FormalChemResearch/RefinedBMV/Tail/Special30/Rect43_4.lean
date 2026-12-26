module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan43_4 : ℕ → ℕ → Cut
  | 43,6 => ⟨32,1,1,false⟩
  | 43,7 => ⟨1,7,5,false⟩
  | 43,8 => ⟨1,4,3,false⟩
  | 44,6 => ⟨32,1,1,false⟩
  | 44,7 => ⟨32,1,1,false⟩
  | 44,8 => ⟨1,5,4,false⟩
  | 45,6 => ⟨32,1,1,false⟩
  | 45,7 => ⟨32,1,1,false⟩
  | 45,8 => ⟨1,5,4,false⟩
  | 46,6 => ⟨32,1,1,false⟩
  | 46,7 => ⟨32,1,1,false⟩
  | 46,8 => ⟨1,5,4,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect43_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 43 4 47 12 := by
  apply area_sound same (f := ⟨791,79,1⟩) (plan := plan43_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
