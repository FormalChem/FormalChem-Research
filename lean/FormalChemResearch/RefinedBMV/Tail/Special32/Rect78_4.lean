module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan78_4 : ℕ → ℕ → Cut
  | 78,6 => ⟨32,7,5,false⟩
  | 79,6 => ⟨128,4,3,false⟩
  | 80,6 => ⟨128,7,5,false⟩
  | 81,6 => ⟨256,4,3,false⟩
  | 82,6 => ⟨0,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect78_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 78 4 83 12 := by
  apply area_sound same (f := ⟨1115,115,1⟩) (plan := plan78_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
