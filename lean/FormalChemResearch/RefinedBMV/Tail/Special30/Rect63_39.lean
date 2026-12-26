module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan63_39 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect63_39 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 63 39 67 48 := by
  apply area_sound same (f := ⟨1135,135,1⟩) (plan := plan63_39) (m := 4) (n := 9)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
