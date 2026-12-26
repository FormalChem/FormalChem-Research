module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan24_31 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect24_31 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 24 31 28 40 := by
  apply area_sound same (f := ⟨712,88,1⟩) (plan := plan24_31) (m := 4) (n := 9)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
