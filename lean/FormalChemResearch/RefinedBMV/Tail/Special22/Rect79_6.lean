module

public import FormalChemResearch.RefinedBMV.Tail.Special22.Terms
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special22
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan79_6 : ℕ → ℕ → Cut
  | 79,6 => ⟨128,4,3,true⟩
  | 80,6 => ⟨128,7,5,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect79_6 : Area rates6 panel22Y panel22 (tailMoves (moves 2 2)) 79 6 81 7 := by
  apply sparse_area same (f := ⟨1052,108,1⟩) (plan := plan79_6) (m := 2) (n := 1)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special22
