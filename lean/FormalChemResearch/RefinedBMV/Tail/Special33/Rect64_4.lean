module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan64_4 : ℕ → ℕ → Cut
  | 64,6 => ⟨128,4,3,false⟩
  | 64,7 => ⟨128,3,2,false⟩
  | 64,8 => ⟨32,7,5,false⟩
  | 65,6 => ⟨128,7,5,false⟩
  | 65,7 => ⟨128,4,3,false⟩
  | 65,8 => ⟨128,2,2,false⟩
  | 66,6 => ⟨128,7,5,false⟩
  | 66,7 => ⟨128,4,3,false⟩
  | 66,8 => ⟨128,3,2,false⟩
  | 67,6 => ⟨0,1,1,false⟩
  | 67,7 => ⟨0,1,1,false⟩
  | 67,8 => ⟨0,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect64_4 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 64 4 68 12 := by
  apply area_sound same (f := ⟨980,100,1⟩) (plan := plan64_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
