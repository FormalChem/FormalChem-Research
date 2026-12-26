module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan18_4 : ℕ → ℕ → Cut
  | 18,6 => ⟨1,3,2,false⟩
  | 18,7 => ⟨1,2,2,false⟩
  | 19,6 => ⟨1,3,2,false⟩
  | 19,7 => ⟨1,2,2,false⟩
  | 20,6 => ⟨1,3,2,false⟩
  | 20,7 => ⟨1,2,2,false⟩
  | 21,6 => ⟨1,4,3,false⟩
  | 21,7 => ⟨1,2,2,false⟩
  | 22,6 => ⟨1,4,3,false⟩
  | 22,7 => ⟨1,2,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect18_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 18 4 23 12 := by
  apply area_sound same (f := ⟨575,55,1⟩) (plan := plan18_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
