module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan8_50 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect8_50 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 8 50 12 60 := by
  apply area_sound same (f := ⟨748,92,1⟩) (plan := plan8_50) (m := 4) (n := 10)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
