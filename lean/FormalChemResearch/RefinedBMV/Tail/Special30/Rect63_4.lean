module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan63_4 : ℕ → ℕ → Cut
  | 63,6 => ⟨32,1,1,false⟩
  | 63,7 => ⟨32,1,1,false⟩
  | 63,8 => ⟨32,1,1,false⟩
  | 64,6 => ⟨32,1,1,false⟩
  | 64,7 => ⟨32,1,1,false⟩
  | 64,8 => ⟨32,1,1,false⟩
  | 65,6 => ⟨32,1,1,false⟩
  | 65,7 => ⟨32,1,1,false⟩
  | 65,8 => ⟨32,1,1,false⟩
  | 66,6 => ⟨32,1,1,false⟩
  | 66,7 => ⟨32,1,1,false⟩
  | 66,8 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect63_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 63 4 67 12 := by
  apply area_sound same (f := ⟨971,99,1⟩) (plan := plan63_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
