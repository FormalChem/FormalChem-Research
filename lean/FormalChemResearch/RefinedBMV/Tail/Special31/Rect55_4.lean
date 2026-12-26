module

public import FormalChemResearch.RefinedBMV.Tail.Special31.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special31
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan55_4 : ℕ → ℕ → Cut
  | 55,6 => ⟨32,1,1,false⟩
  | 55,7 => ⟨1,5,4,false⟩
  | 56,6 => ⟨32,1,1,false⟩
  | 56,7 => ⟨1,5,4,false⟩
  | 57,6 => ⟨32,1,1,false⟩
  | 57,7 => ⟨1,7,5,false⟩
  | 58,6 => ⟨32,1,1,false⟩
  | 58,7 => ⟨1,7,5,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect55_4 : Area rates6 panel31Y panel31 (tailMoves (moves 3 1)) 55 4 59 12 := by
  apply area_sound same (f := ⟨899,91,1⟩) (plan := plan55_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special31
