module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan15_4 : ℕ → ℕ → Cut
  | 15,6 => ⟨1,2,2,false⟩
  | 15,7 => ⟨1,1,1,false⟩
  | 16,6 => ⟨1,2,2,false⟩
  | 16,7 => ⟨1,1,1,false⟩
  | 17,6 => ⟨1,2,2,false⟩
  | 17,7 => ⟨1,1,1,false⟩
  | 18,6 => ⟨1,3,2,false⟩
  | 18,7 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect15_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 15 4 19 12 := by
  apply area_sound same (f := ⟨539,51,1⟩) (plan := plan15_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
