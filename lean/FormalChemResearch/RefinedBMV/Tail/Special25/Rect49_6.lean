module

public import FormalChemResearch.RefinedBMV.Tail.Special25.Terms8
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special25
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan49_6 : ℕ → ℕ → Cut
  | 49,6 => ⟨128,4,3,true⟩
  | 49,7 => ⟨32,4,3,true⟩
  | 50,6 => ⟨128,5,4,true⟩
  | 50,7 => ⟨32,4,3,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect49_6 : Area rates11 panel25Y panel25 (tailMoves (moves 2 5)) 49 6 51 8 := by
  apply sparse_area same (f := ⟨791,79,1⟩) (plan := plan49_6) (m := 2) (n := 2)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special25
