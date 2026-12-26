module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan63_25 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect63_25 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 63 25 68 38 := by
  apply area_sound same (f := ⟨1054,126,1⟩) (plan := plan63_25) (m := 5) (n := 13)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
