module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan39_4 : ℕ → ℕ → Cut
  | 39,6 => ⟨32,1,1,false⟩
  | 39,7 => ⟨1,7,5,false⟩
  | 39,8 => ⟨1,3,2,false⟩
  | 40,6 => ⟨32,1,1,false⟩
  | 40,7 => ⟨1,7,5,false⟩
  | 40,8 => ⟨1,4,3,false⟩
  | 41,6 => ⟨32,1,1,false⟩
  | 41,7 => ⟨1,7,5,false⟩
  | 41,8 => ⟨1,4,3,false⟩
  | 42,6 => ⟨32,1,1,false⟩
  | 42,7 => ⟨1,7,5,false⟩
  | 42,8 => ⟨1,4,3,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect39_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 39 4 43 12 := by
  apply area_sound same (f := ⟨755,75,1⟩) (plan := plan39_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
