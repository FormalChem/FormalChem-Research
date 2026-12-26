module

public import FormalChemResearch.RefinedBMV.Tail.Special22.Terms
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special22
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan4_15 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect4_15 : Area rates6 panel22Y panel22 (tailMoves (moves 2 2)) 4 15 5 20 := by
  apply sparse_area same (f := ⟨325,45,1⟩) (plan := plan4_15) (m := 1) (n := 5)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special22
