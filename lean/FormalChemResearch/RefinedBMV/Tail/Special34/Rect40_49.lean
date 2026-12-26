module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan40_49 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect40_49 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 40 49 44 58 := by
  apply area_sound same (f := ⟨1018,122,1⟩) (plan := plan40_49) (m := 4) (n := 9)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
