module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan73_4 : ℕ → ℕ → Cut
  | 73,6 => ⟨32,2,2,false⟩
  | 74,6 => ⟨32,3,2,false⟩
  | 75,6 => ⟨32,3,2,false⟩
  | 76,6 => ⟨32,4,3,false⟩
  | 77,6 => ⟨32,5,4,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect73_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 73 4 78 12 := by
  apply area_sound same (f := ⟨1070,110,1⟩) (plan := plan73_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
