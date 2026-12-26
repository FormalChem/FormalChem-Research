module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan48_4 : ℕ → ℕ → Cut
  | 48,6 => ⟨32,1,1,false⟩
  | 48,7 => ⟨32,1,1,false⟩
  | 48,8 => ⟨1,5,4,false⟩
  | 49,6 => ⟨32,1,1,false⟩
  | 49,7 => ⟨32,1,1,false⟩
  | 49,8 => ⟨1,5,4,false⟩
  | 50,6 => ⟨32,1,1,false⟩
  | 50,7 => ⟨32,1,1,false⟩
  | 50,8 => ⟨1,7,5,false⟩
  | 51,6 => ⟨32,1,1,false⟩
  | 51,7 => ⟨32,1,1,false⟩
  | 51,8 => ⟨1,7,5,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect48_4 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 48 4 52 12 := by
  apply area_sound same (f := ⟨836,84,1⟩) (plan := plan48_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
