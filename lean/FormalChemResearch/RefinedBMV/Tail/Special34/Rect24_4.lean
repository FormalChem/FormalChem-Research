module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan24_4 : ℕ → ℕ → Cut
  | 24,6 => ⟨1,5,4,false⟩
  | 24,7 => ⟨1,4,3,false⟩
  | 25,6 => ⟨1,5,4,false⟩
  | 25,7 => ⟨1,4,3,false⟩
  | 26,6 => ⟨1,7,5,false⟩
  | 26,7 => ⟨1,4,3,false⟩
  | 27,6 => ⟨1,7,5,false⟩
  | 27,7 => ⟨1,3,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect24_4 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 24 4 28 12 := by
  apply area_sound same (f := ⟨620,60,1⟩) (plan := plan24_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
