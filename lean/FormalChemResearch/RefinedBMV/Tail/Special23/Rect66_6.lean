module

public import FormalChemResearch.RefinedBMV.Tail.Special23.Terms
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special23
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan66_6 : ℕ → ℕ → Cut
  | 66,6 => ⟨128,7,5,true⟩
  | 66,7 => ⟨128,3,2,true⟩
  | 67,6 => ⟨0,1,1,true⟩
  | 67,7 => ⟨0,1,1,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect66_6 : Area rates10 panel23Y panel23 (tailMoves (moves 2 3)) 66 6 68 8 := by
  apply sparse_area same (f := ⟨944,96,1⟩) (plan := plan66_6) (m := 2) (n := 2)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special23
