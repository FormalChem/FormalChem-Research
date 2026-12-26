module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan38_28 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect38_28 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 38 28 43 42 := by
  apply area_sound same (f := ⟨860,105,1⟩) (plan := plan38_28) (m := 5) (n := 14)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
