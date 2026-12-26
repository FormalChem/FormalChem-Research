module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan4_4 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect4_4 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 4 4 9 12 := by
  apply area_sound same (f := ⟨284,41,1⟩) (plan := plan4_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
