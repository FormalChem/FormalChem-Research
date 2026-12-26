module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan36_4 : ℕ → ℕ → Cut
  | 36,6 => ⟨32,1,1,false⟩
  | 36,7 => ⟨1,7,5,false⟩
  | 36,8 => ⟨1,2,2,false⟩
  | 37,6 => ⟨32,1,1,false⟩
  | 37,7 => ⟨1,7,5,false⟩
  | 37,8 => ⟨1,2,2,false⟩
  | 38,6 => ⟨32,1,1,false⟩
  | 38,7 => ⟨1,7,5,false⟩
  | 38,8 => ⟨1,2,2,false⟩
  | 39,6 => ⟨32,1,1,false⟩
  | 39,7 => ⟨1,7,5,false⟩
  | 39,8 => ⟨1,2,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect36_4 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 36 4 40 12 := by
  apply area_sound same (f := ⟨728,72,1⟩) (plan := plan36_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
