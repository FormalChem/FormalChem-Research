module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan40_4 : ℕ → ℕ → Cut
  | 40,6 => ⟨32,1,1,false⟩
  | 40,7 => ⟨1,7,5,false⟩
  | 40,8 => ⟨1,2,2,false⟩
  | 41,6 => ⟨32,1,1,false⟩
  | 41,7 => ⟨32,1,1,false⟩
  | 41,8 => ⟨1,3,2,false⟩
  | 42,6 => ⟨32,1,1,false⟩
  | 42,7 => ⟨32,1,1,false⟩
  | 42,8 => ⟨1,3,2,false⟩
  | 43,6 => ⟨32,1,1,false⟩
  | 43,7 => ⟨32,1,1,false⟩
  | 43,8 => ⟨1,3,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect40_4 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 40 4 44 12 := by
  apply area_sound same (f := ⟨764,76,1⟩) (plan := plan40_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
