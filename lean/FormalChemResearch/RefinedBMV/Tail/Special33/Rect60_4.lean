module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan60_4 : ℕ → ℕ → Cut
  | 60,6 => ⟨32,3,2,false⟩
  | 60,7 => ⟨32,2,2,false⟩
  | 60,8 => ⟨32,1,1,false⟩
  | 61,6 => ⟨32,3,2,false⟩
  | 61,7 => ⟨32,2,2,false⟩
  | 61,8 => ⟨32,2,2,false⟩
  | 62,6 => ⟨32,4,3,false⟩
  | 62,7 => ⟨32,4,3,false⟩
  | 62,8 => ⟨32,4,3,false⟩
  | 63,6 => ⟨32,7,5,false⟩
  | 63,7 => ⟨128,3,2,false⟩
  | 63,8 => ⟨32,5,4,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect60_4 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 60 4 64 12 := by
  apply area_sound same (f := ⟨944,96,1⟩) (plan := plan60_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
