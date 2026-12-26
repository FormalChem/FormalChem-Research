module

public import FormalChemResearch.RefinedBMV.Tail.Special31.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special31
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan79_48 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect79_48 : Area rates6 panel31Y panel31 (tailMoves (moves 3 1)) 79 48 83 57 := by
  apply area_sound same (f := ⟨1360,160,1⟩) (plan := plan79_48) (m := 4) (n := 9)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special31
