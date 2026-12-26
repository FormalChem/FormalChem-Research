module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan8_58 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect8_58 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 8 58 12 68 := by
  apply area_sound same (f := ⟨820,100,1⟩) (plan := plan8_58) (m := 4) (n := 10)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
