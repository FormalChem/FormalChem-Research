module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan48_40 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect48_40 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 48 40 52 49 := by
  apply area_sound same (f := ⟨1009,121,1⟩) (plan := plan48_40) (m := 4) (n := 9)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
