module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan64_21 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect64_21 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 64 21 68 30 := by
  apply area_sound same (f := ⟨982,118,1⟩) (plan := plan64_21) (m := 4) (n := 9)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
