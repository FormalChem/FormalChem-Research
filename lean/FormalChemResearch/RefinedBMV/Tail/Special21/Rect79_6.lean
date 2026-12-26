module

public import FormalChemResearch.RefinedBMV.Tail.Special21.Terms
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special21
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan79_6 : ℕ → ℕ → Cut
  | 79,6 => ⟨128,4,3,true⟩
  | 79,7 => ⟨32,5,4,true⟩
  | 80,6 => ⟨128,7,5,true⟩
  | 80,7 => ⟨32,7,5,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect79_6 : Area rates6 panel21Y panel21 (tailMoves (moves 2 1)) 79 6 81 8 := by
  apply sparse_area same (f := ⟨1061,109,1⟩) (plan := plan79_6) (m := 2) (n := 2)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special21
