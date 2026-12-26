module

public import FormalChemResearch.RefinedBMV.Tail.Special23.Terms
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special23
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan64_6 : ℕ → ℕ → Cut
  | 64,6 => ⟨128,4,3,true⟩
  | 64,7 => ⟨32,7,5,true⟩
  | 65,6 => ⟨128,7,5,true⟩
  | 65,7 => ⟨128,3,2,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect64_6 : Area rates10 panel23Y panel23 (tailMoves (moves 2 3)) 64 6 66 8 := by
  apply sparse_area same (f := ⟨926,94,1⟩) (plan := plan64_6) (m := 2) (n := 2)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special23
