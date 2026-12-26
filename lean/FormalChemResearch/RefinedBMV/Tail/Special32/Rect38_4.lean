module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan38_4 : ℕ → ℕ → Cut
  | 38,6 => ⟨32,1,1,false⟩
  | 39,6 => ⟨32,1,1,false⟩
  | 40,6 => ⟨32,1,1,false⟩
  | 41,6 => ⟨32,1,1,false⟩
  | 42,6 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect38_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 38 4 43 12 := by
  apply area_sound same (f := ⟨755,75,1⟩) (plan := plan38_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
