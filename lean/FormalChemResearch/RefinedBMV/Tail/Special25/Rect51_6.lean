module

public import FormalChemResearch.RefinedBMV.Tail.Special25.Terms8
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special25
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan51_6 : ℕ → ℕ → Cut
  | 51,6 => ⟨128,5,4,true⟩
  | 51,7 => ⟨32,5,4,true⟩
  | 52,6 => ⟨0,1,1,true⟩
  | 52,7 => ⟨0,1,1,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect51_6 : Area rates11 panel25Y panel25 (tailMoves (moves 2 5)) 51 6 53 8 := by
  apply sparse_area same (f := ⟨809,81,1⟩) (plan := plan51_6) (m := 2) (n := 2)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special25
