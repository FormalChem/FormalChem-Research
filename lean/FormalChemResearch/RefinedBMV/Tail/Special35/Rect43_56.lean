module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan43_56 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect43_56 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 43 56 48 71 := by
  apply area_sound same (f := ⟨1166,139,1⟩) (plan := plan43_56) (m := 5) (n := 15)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
