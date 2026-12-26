module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan32_30 : ℕ → ℕ → Cut
  | _,_ => ⟨1,0,0,false⟩

theorem rect32_30 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 32 30 36 40 := by
  apply area_sound same (f := ⟨784,96,1⟩) (plan := plan32_30) (m := 4) (n := 10)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
