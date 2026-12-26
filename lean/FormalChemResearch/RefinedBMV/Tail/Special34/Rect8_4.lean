module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan8_4 : ℕ → ℕ → Cut
  | 10,9 => ⟨1,1,1,false⟩
  | 11,8 => ⟨1,1,1,false⟩
  | 11,9 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect8_4 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 8 4 12 12 := by
  apply area_sound same (f := ⟨476,44,1⟩) (plan := plan8_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
