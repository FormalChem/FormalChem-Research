module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan8_4 : ℕ → ℕ → Cut
  | 10,9 => ⟨1,1,1,false⟩
  | 11,8 => ⟨1,1,1,false⟩
  | 12,7 => ⟨1,1,1,false⟩
  | 12,8 => ⟨1,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect8_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 8 4 13 12 := by
  apply area_sound same (f := ⟨485,45,1⟩) (plan := plan8_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
