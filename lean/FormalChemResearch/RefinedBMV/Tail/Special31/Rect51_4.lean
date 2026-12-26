module

public import FormalChemResearch.RefinedBMV.Tail.Special31.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special31
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan51_4 : ℕ → ℕ → Cut
  | 51,6 => ⟨32,1,1,false⟩
  | 51,7 => ⟨1,4,3,false⟩
  | 52,6 => ⟨32,1,1,false⟩
  | 52,7 => ⟨1,5,4,false⟩
  | 53,6 => ⟨32,1,1,false⟩
  | 53,7 => ⟨1,5,4,false⟩
  | 54,6 => ⟨32,1,1,false⟩
  | 54,7 => ⟨1,5,4,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect51_4 : Area rates6 panel31Y panel31 (tailMoves (moves 3 1)) 51 4 55 12 := by
  apply area_sound same (f := ⟨863,87,1⟩) (plan := plan51_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special31
