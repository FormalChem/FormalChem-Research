module

public import FormalChemResearch.RefinedBMV.Tail.Special35.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special35
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan51_4 : ℕ → ℕ → Cut
  | 51,6 => ⟨128,5,4,false⟩
  | 51,7 => ⟨32,7,5,false⟩
  | 51,8 => ⟨32,4,3,false⟩
  | 52,6 => ⟨0,1,1,false⟩
  | 52,7 => ⟨0,1,1,false⟩
  | 52,8 => ⟨0,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect51_4 : Area rates11 panel35Y panel35 (tailMoves (moves 3 5)) 51 4 53 12 := by
  apply area_sound same (f := ⟨845,85,1⟩) (plan := plan51_4) (m := 2) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special35
