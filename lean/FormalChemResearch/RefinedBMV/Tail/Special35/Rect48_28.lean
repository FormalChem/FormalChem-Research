module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan48_28 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect48_28 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 48 28 53 42 := by
  apply area_sound same (f := ⟨950,115,1⟩) (plan := plan48_28) (m := 5) (n := 14)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
