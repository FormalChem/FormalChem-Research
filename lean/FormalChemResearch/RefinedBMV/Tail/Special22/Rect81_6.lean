module

public import FormalChemResearch.RefinedBMV.Tail.Special22.Terms
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special22
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan81_6 : ℕ → ℕ → Cut
  | 81,6 => ⟨256,4,3,true⟩
  | 82,6 => ⟨0,1,1,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect81_6 : Area rates6 panel22Y panel22 (tailMoves (moves 2 2)) 81 6 83 7 := by
  apply sparse_area same (f := ⟨1070,110,1⟩) (plan := plan81_6) (m := 2) (n := 1)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special22
