module

public import FormalChemResearch.RefinedBMV.Tail.Special34.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special34
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan12_4 : ℕ → ℕ → Cut
  | 12,7 => ⟨1,1,1,false⟩
  | 12,8 => ⟨1,1,1,false⟩
  | 12,9 => ⟨1,1,1,false⟩
  | 13,6 => ⟨1,1,1,false⟩
  | 13,7 => ⟨1,1,1,false⟩
  | 13,8 => ⟨1,1,1,false⟩
  | 13,9 => ⟨1,1,1,false⟩
  | 14,6 => ⟨1,1,1,false⟩
  | 14,7 => ⟨1,1,1,false⟩
  | 14,8 => ⟨1,1,1,false⟩
  | 14,9 => ⟨1,1,1,false⟩
  | 15,6 => ⟨1,2,2,false⟩
  | 15,7 => ⟨1,2,2,false⟩
  | 15,8 => ⟨1,1,1,false⟩
  | 15,9 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect12_4 : Area rates10 panel34Y panel34 (tailMoves (moves 3 4)) 12 4 16 12 := by
  apply area_sound same (f := ⟨512,48,1⟩) (plan := plan12_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special34
