module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan4_31 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect4_31 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 4 31 8 40 := by
  apply area_sound same (f := ⟨532,68,1⟩) (plan := plan4_31) (m := 4) (n := 9)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
