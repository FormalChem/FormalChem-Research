module

public import FormalChemResearch.RefinedBMV.Tail.Special30.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special30
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan23_4 : ℕ → ℕ → Cut
  | 23,6 => ⟨1,4,3,false⟩
  | 23,7 => ⟨1,2,2,false⟩
  | 24,6 => ⟨1,4,3,false⟩
  | 24,7 => ⟨1,2,2,false⟩
  | 24,8 => ⟨1,1,1,false⟩
  | 25,6 => ⟨1,5,4,false⟩
  | 25,7 => ⟨1,3,2,false⟩
  | 25,8 => ⟨1,1,1,false⟩
  | 26,6 => ⟨1,5,4,false⟩
  | 26,7 => ⟨1,3,2,false⟩
  | 26,8 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect23_4 : Area rates6 panel30Y panel30 (tailMoves (moves 3 0)) 23 4 27 12 := by
  apply area_sound same (f := ⟨611,59,1⟩) (plan := plan23_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special30
