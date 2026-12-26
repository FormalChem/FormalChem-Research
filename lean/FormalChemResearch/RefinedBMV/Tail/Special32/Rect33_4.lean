module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan33_4 : ℕ → ℕ → Cut
  | 33,6 => ⟨1,7,5,false⟩
  | 34,6 => ⟨32,1,1,false⟩
  | 35,6 => ⟨32,1,1,false⟩
  | 36,6 => ⟨32,1,1,false⟩
  | 37,6 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect33_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 33 4 38 12 := by
  apply area_sound same (f := ⟨710,70,1⟩) (plan := plan33_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
