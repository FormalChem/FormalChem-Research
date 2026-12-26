module

public import FormalChemResearch.RefinedBMV.Tail.Special31.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special31
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan31_4 : ℕ → ℕ → Cut
  | 31,6 => ⟨1,7,5,false⟩
  | 31,7 => ⟨1,1,1,false⟩
  | 32,6 => ⟨1,7,5,false⟩
  | 32,7 => ⟨1,1,1,false⟩
  | 33,6 => ⟨1,7,5,false⟩
  | 33,7 => ⟨1,2,2,false⟩
  | 34,6 => ⟨32,1,1,false⟩
  | 34,7 => ⟨1,2,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect31_4 : Area rates6 panel31Y panel31 (tailMoves (moves 3 1)) 31 4 35 12 := by
  apply area_sound same (f := ⟨683,67,1⟩) (plan := plan31_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special31
