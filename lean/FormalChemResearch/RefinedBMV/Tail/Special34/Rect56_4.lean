module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan56_4 : ℕ → ℕ → Cut
  | 56,6 => ⟨32,2,2,false⟩
  | 57,6 => ⟨32,2,2,false⟩
  | 58,6 => ⟨32,2,2,false⟩
  | 59,6 => ⟨32,2,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect56_4 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 56 4 60 12 := by
  apply area_sound same (f := ⟨908,92,1⟩) (plan := plan56_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
