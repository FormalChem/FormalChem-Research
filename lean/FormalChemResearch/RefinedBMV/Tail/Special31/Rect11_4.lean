module

public import FormalChemResearch.RefinedBMV.Tail.Special31.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special31
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan11_4 : ℕ → ℕ → Cut
  | 11,8 => ⟨1,1,1,false⟩
  | 12,7 => ⟨1,1,1,false⟩
  | 13,6 => ⟨1,1,1,false⟩
  | 13,7 => ⟨1,1,1,false⟩
  | 14,6 => ⟨1,1,1,false⟩
  | 14,7 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect11_4 : Area rates6 panel31Y panel31 (tailMoves (moves 3 1)) 11 4 15 12 := by
  apply area_sound same (f := ⟨503,47,1⟩) (plan := plan11_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special31
