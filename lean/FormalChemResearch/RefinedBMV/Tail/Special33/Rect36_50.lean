module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan36_50 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect36_50 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 36 50 40 60 := by
  apply area_sound same (f := ⟨1000,120,1⟩) (plan := plan36_50) (m := 4) (n := 10)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
