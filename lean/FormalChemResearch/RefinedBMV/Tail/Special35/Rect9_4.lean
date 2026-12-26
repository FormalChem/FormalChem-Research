module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan9_4 : ℕ → ℕ → Cut
  | 9,10 => ⟨1,1,1,false⟩
  | 10,9 => ⟨1,1,1,false⟩
  | 10,10 => ⟨1,1,1,false⟩
  | 11,8 => ⟨1,1,1,false⟩
  | 11,9 => ⟨1,1,1,false⟩
  | 11,10 => ⟨1,1,1,false⟩
  | 12,7 => ⟨1,1,1,false⟩
  | 12,8 => ⟨1,1,1,false⟩
  | 12,9 => ⟨1,1,1,false⟩
  | 12,10 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect9_4 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 9 4 13 12 := by
  apply area_sound same (f := ⟨485,45,1⟩) (plan := plan9_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
