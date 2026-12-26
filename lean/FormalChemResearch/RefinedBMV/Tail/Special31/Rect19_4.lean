module

public import FormalChemResearch.RefinedBMV.Tail.Special31.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special31
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan19_4 : ℕ → ℕ → Cut
  | 19,6 => ⟨1,3,2,false⟩
  | 20,6 => ⟨1,3,2,false⟩
  | 21,6 => ⟨1,4,3,false⟩
  | 22,6 => ⟨1,4,3,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect19_4 : Area rates6 panel31Y panel31 (tailMoves (moves 3 1)) 19 4 23 12 := by
  apply area_sound same (f := ⟨575,55,1⟩) (plan := plan19_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special31
