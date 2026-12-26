module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan56_40 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect56_40 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 56 40 60 50 := by
  apply area_sound same (f := ⟨1090,130,1⟩) (plan := plan56_40) (m := 4) (n := 10)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
