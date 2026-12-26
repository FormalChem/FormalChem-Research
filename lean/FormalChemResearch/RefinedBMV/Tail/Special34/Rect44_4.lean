module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan44_4 : ℕ → ℕ → Cut
  | 44,6 => ⟨32,1,1,false⟩
  | 45,6 => ⟨32,1,1,false⟩
  | 46,6 => ⟨32,1,1,false⟩
  | 47,6 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect44_4 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 44 4 48 12 := by
  apply area_sound same (f := ⟨800,80,1⟩) (plan := plan44_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
