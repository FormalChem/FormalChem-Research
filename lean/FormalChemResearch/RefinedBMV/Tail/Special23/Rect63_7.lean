module

public import FormalChemResearch.RefinedBMV.Tail.Special23.Terms
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special23
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan63_7 : ℕ → ℕ → Cut
  | 63,7 => ⟨32,7,5,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect63_7 : Area rates10 panel23Y panel23 (tailMoves (moves 2 3)) 63 7 64 8 := by
  apply sparse_area same (f := ⟨908,92,1⟩) (plan := plan63_7) (m := 1) (n := 1)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special23
