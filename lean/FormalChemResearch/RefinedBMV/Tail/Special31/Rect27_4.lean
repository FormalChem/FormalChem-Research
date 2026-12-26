module

public import FormalChemResearch.RefinedBMV.Tail.Special31.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special31
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan27_4 : ℕ → ℕ → Cut
  | 27,6 => ⟨1,5,4,false⟩
  | 27,7 => ⟨1,1,1,false⟩
  | 28,6 => ⟨1,7,5,false⟩
  | 28,7 => ⟨1,1,1,false⟩
  | 29,6 => ⟨1,7,5,false⟩
  | 29,7 => ⟨1,1,1,false⟩
  | 30,6 => ⟨1,7,5,false⟩
  | 30,7 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect27_4 : Area rates6 panel31Y panel31 (tailMoves (moves 3 1)) 27 4 31 12 := by
  apply area_sound same (f := ⟨647,63,1⟩) (plan := plan27_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special31
