module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan64_4 : ℕ → ℕ → Cut
  | 64,6 => ⟨128,4,3,false⟩
  | 65,6 => ⟨128,7,5,false⟩
  | 66,6 => ⟨128,7,5,false⟩
  | 67,6 => ⟨0,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect64_4 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 64 4 68 12 := by
  apply area_sound same (f := ⟨980,100,1⟩) (plan := plan64_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
