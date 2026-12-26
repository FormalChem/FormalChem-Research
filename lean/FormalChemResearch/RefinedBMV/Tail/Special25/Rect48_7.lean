module

public import FormalChemResearch.RefinedBMV.Tail.Special25.Terms8
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special25
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan48_7 : ℕ → ℕ → Cut
  | 48,7 => ⟨32,3,2,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect48_7 : Area rates11 panel25Y panel25 (tailMoves (moves 2 5)) 48 7 49 8 := by
  apply sparse_area same (f := ⟨773,77,1⟩) (plan := plan48_7) (m := 1) (n := 1)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special25
