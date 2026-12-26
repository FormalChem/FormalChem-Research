module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan58_4 : ℕ → ℕ → Cut
  | 58,6 => ⟨32,1,1,false⟩
  | 59,6 => ⟨32,1,1,false⟩
  | 60,6 => ⟨32,1,1,false⟩
  | 61,6 => ⟨32,1,1,false⟩
  | 62,6 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect58_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 58 4 63 12 := by
  apply area_sound same (f := ⟨935,95,1⟩) (plan := plan58_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
