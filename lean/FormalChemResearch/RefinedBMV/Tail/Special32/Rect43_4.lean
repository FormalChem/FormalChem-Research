module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan43_4 : ℕ → ℕ → Cut
  | 43,6 => ⟨32,1,1,false⟩
  | 44,6 => ⟨32,1,1,false⟩
  | 45,6 => ⟨32,1,1,false⟩
  | 46,6 => ⟨32,1,1,false⟩
  | 47,6 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect43_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 43 4 48 12 := by
  apply area_sound same (f := ⟨800,80,1⟩) (plan := plan43_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
