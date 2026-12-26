module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan28_4 : ℕ → ℕ → Cut
  | 28,6 => ⟨1,7,5,false⟩
  | 28,7 => ⟨1,3,2,false⟩
  | 29,6 => ⟨1,7,5,false⟩
  | 29,7 => ⟨1,4,3,false⟩
  | 30,6 => ⟨32,1,1,false⟩
  | 30,7 => ⟨1,4,3,false⟩
  | 31,6 => ⟨32,1,1,false⟩
  | 31,7 => ⟨1,4,3,false⟩
  | 31,8 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect28_4 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 28 4 32 12 := by
  apply area_sound same (f := ⟨656,64,1⟩) (plan := plan28_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
