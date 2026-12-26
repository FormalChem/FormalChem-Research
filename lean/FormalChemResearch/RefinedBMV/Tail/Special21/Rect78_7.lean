module

public import FormalChemResearch.RefinedBMV.Tail.Special21.Terms
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special21
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan78_7 : ℕ → ℕ → Cut
  | 78,7 => ⟨32,3,2,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect78_7 : Area rates6 panel21Y panel21 (tailMoves (moves 2 1)) 78 7 79 8 := by
  apply sparse_area same (f := ⟨1043,107,1⟩) (plan := plan78_7) (m := 1) (n := 1)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special21
