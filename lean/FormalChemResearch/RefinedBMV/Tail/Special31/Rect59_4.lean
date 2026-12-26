module

public import FormalChemResearch.RefinedBMV.Tail.Special31.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special31
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan59_4 : ℕ → ℕ → Cut
  | 59,6 => ⟨32,1,1,false⟩
  | 59,7 => ⟨1,7,5,false⟩
  | 60,6 => ⟨32,1,1,false⟩
  | 60,7 => ⟨1,7,5,false⟩
  | 61,6 => ⟨32,1,1,false⟩
  | 61,7 => ⟨1,7,5,false⟩
  | 62,6 => ⟨32,1,1,false⟩
  | 62,7 => ⟨1,7,5,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect59_4 : Area rates6 panel31Y panel31 (tailMoves (moves 3 1)) 59 4 63 12 := by
  apply area_sound same (f := ⟨935,95,1⟩) (plan := plan59_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special31
