module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan12_21 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect12_21 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 12 21 16 31 := by
  apply area_sound same (f := ⟨523,67,1⟩) (plan := plan12_21) (m := 4) (n := 10)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
