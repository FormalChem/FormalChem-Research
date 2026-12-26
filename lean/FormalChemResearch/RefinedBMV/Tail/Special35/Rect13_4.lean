module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan13_4 : ℕ → ℕ → Cut
  | 13,6 => ⟨1,1,1,false⟩
  | 13,7 => ⟨1,1,1,false⟩
  | 13,8 => ⟨1,1,1,false⟩
  | 13,9 => ⟨1,1,1,false⟩
  | 13,10 => ⟨1,1,1,false⟩
  | 14,6 => ⟨1,1,1,false⟩
  | 14,7 => ⟨1,1,1,false⟩
  | 14,8 => ⟨1,1,1,false⟩
  | 14,9 => ⟨1,1,1,false⟩
  | 15,6 => ⟨1,2,2,false⟩
  | 15,7 => ⟨1,1,1,false⟩
  | 15,8 => ⟨1,2,2,false⟩
  | 15,9 => ⟨1,1,1,false⟩
  | 16,6 => ⟨1,2,2,false⟩
  | 16,7 => ⟨1,2,2,false⟩
  | 16,8 => ⟨1,2,2,false⟩
  | 16,9 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect13_4 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 13 4 17 12 := by
  apply area_sound same (f := ⟨521,49,1⟩) (plan := plan13_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
