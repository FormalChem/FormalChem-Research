module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan40_4 : ℕ → ℕ → Cut
  | 40,6 => ⟨32,1,1,false⟩
  | 41,6 => ⟨32,1,1,false⟩
  | 42,6 => ⟨32,1,1,false⟩
  | 43,6 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect40_4 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 40 4 44 12 := by
  apply area_sound same (f := ⟨764,76,1⟩) (plan := plan40_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
