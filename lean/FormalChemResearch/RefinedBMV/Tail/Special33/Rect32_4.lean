module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan32_4 : ℕ → ℕ → Cut
  | 32,6 => ⟨32,1,1,false⟩
  | 32,7 => ⟨1,5,4,false⟩
  | 32,8 => ⟨1,1,1,false⟩
  | 33,6 => ⟨32,1,1,false⟩
  | 33,7 => ⟨1,5,4,false⟩
  | 33,8 => ⟨1,1,1,false⟩
  | 34,6 => ⟨32,1,1,false⟩
  | 34,7 => ⟨1,5,4,false⟩
  | 34,8 => ⟨1,1,1,false⟩
  | 35,6 => ⟨32,1,1,false⟩
  | 35,7 => ⟨1,7,5,false⟩
  | 35,8 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect32_4 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 32 4 36 12 := by
  apply area_sound same (f := ⟨692,68,1⟩) (plan := plan32_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
