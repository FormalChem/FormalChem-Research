module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan16_4 : ℕ → ℕ → Cut
  | 16,6 => ⟨1,2,2,false⟩
  | 16,7 => ⟨1,2,2,false⟩
  | 16,8 => ⟨1,2,2,false⟩
  | 16,9 => ⟨1,1,1,false⟩
  | 17,6 => ⟨1,2,2,false⟩
  | 17,7 => ⟨1,2,2,false⟩
  | 17,8 => ⟨1,2,2,false⟩
  | 18,6 => ⟨1,3,2,false⟩
  | 18,7 => ⟨1,3,2,false⟩
  | 18,8 => ⟨1,2,2,false⟩
  | 19,6 => ⟨1,3,2,false⟩
  | 19,7 => ⟨1,3,2,false⟩
  | 19,8 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect16_4 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 16 4 20 12 := by
  apply area_sound same (f := ⟨548,52,1⟩) (plan := plan16_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
