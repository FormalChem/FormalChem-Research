module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan75_4 : ℕ → ℕ → Cut
  | 75,6 => ⟨32,3,2,false⟩
  | 75,7 => ⟨32,2,2,false⟩
  | 75,8 => ⟨32,2,2,false⟩
  | 76,6 => ⟨32,4,3,false⟩
  | 76,7 => ⟨32,3,2,false⟩
  | 76,8 => ⟨32,3,2,false⟩
  | 77,6 => ⟨32,5,4,false⟩
  | 77,7 => ⟨32,5,4,false⟩
  | 77,8 => ⟨32,7,5,false⟩
  | 78,6 => ⟨32,7,5,false⟩
  | 78,7 => ⟨128,3,2,false⟩
  | 78,8 => ⟨128,3,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect75_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 75 4 79 12 := by
  apply area_sound same (f := ⟨1079,111,1⟩) (plan := plan75_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
