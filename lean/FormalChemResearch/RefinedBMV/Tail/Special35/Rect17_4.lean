module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan17_4 : ℕ → ℕ → Cut
  | 17,6 => ⟨1,2,2,false⟩
  | 17,7 => ⟨1,2,2,false⟩
  | 17,8 => ⟨1,3,2,false⟩
  | 17,9 => ⟨1,1,1,false⟩
  | 18,6 => ⟨1,3,2,false⟩
  | 18,7 => ⟨1,3,2,false⟩
  | 18,8 => ⟨1,3,2,false⟩
  | 18,9 => ⟨1,1,1,false⟩
  | 19,6 => ⟨1,3,2,false⟩
  | 19,7 => ⟨1,3,2,false⟩
  | 19,8 => ⟨1,3,2,false⟩
  | 19,9 => ⟨1,1,1,false⟩
  | 20,6 => ⟨1,4,3,false⟩
  | 20,7 => ⟨1,4,3,false⟩
  | 20,8 => ⟨1,3,2,false⟩
  | 21,6 => ⟨1,4,3,false⟩
  | 21,7 => ⟨1,4,3,false⟩
  | 21,8 => ⟨1,3,2,false⟩
  | 22,6 => ⟨1,5,4,false⟩
  | 22,7 => ⟨1,5,4,false⟩
  | 22,8 => ⟨1,3,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect17_4 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 17 4 23 12 := by
  apply area_sound same (f := ⟨575,55,1⟩) (plan := plan17_4) (m := 6) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
