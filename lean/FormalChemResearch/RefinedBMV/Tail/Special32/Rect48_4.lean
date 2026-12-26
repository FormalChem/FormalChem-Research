module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan48_4 : ℕ → ℕ → Cut
  | 48,6 => ⟨32,1,1,false⟩
  | 49,6 => ⟨32,1,1,false⟩
  | 50,6 => ⟨32,1,1,false⟩
  | 51,6 => ⟨32,1,1,false⟩
  | 52,6 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect48_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 48 4 53 12 := by
  apply area_sound same (f := ⟨845,85,1⟩) (plan := plan48_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
