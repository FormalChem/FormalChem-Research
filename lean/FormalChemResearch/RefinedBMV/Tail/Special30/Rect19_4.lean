module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan19_4 : ℕ → ℕ → Cut
  | 19,6 => ⟨1,3,2,false⟩
  | 19,7 => ⟨1,1,1,false⟩
  | 20,6 => ⟨1,3,2,false⟩
  | 20,7 => ⟨1,2,2,false⟩
  | 21,6 => ⟨1,4,3,false⟩
  | 21,7 => ⟨1,2,2,false⟩
  | 22,6 => ⟨1,4,3,false⟩
  | 22,7 => ⟨1,2,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect19_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 19 4 23 12 := by
  apply area_sound same (f := ⟨575,55,1⟩) (plan := plan19_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
