module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan23_4 : ℕ → ℕ → Cut
  | 23,6 => ⟨1,5,4,false⟩
  | 23,7 => ⟨1,5,4,false⟩
  | 23,8 => ⟨1,3,2,false⟩
  | 24,6 => ⟨1,7,5,false⟩
  | 24,7 => ⟨1,7,5,false⟩
  | 24,8 => ⟨1,2,2,false⟩
  | 25,6 => ⟨1,7,5,false⟩
  | 25,7 => ⟨1,7,5,false⟩
  | 25,8 => ⟨1,1,1,false⟩
  | 26,6 => ⟨1,7,5,false⟩
  | 26,7 => ⟨1,7,5,false⟩
  | 27,6 => ⟨32,2,2,false⟩
  | 27,7 => ⟨1,7,5,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect23_4 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 23 4 28 12 := by
  apply area_sound same (f := ⟨620,60,1⟩) (plan := plan23_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
