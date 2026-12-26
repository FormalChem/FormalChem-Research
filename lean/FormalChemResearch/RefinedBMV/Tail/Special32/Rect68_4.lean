module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan68_4 : ℕ → ℕ → Cut
  | 68,6 => ⟨32,1,1,false⟩
  | 69,6 => ⟨32,2,2,false⟩
  | 70,6 => ⟨32,2,2,false⟩
  | 71,6 => ⟨32,2,2,false⟩
  | 72,6 => ⟨32,2,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect68_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 68 4 73 12 := by
  apply area_sound same (f := ⟨1025,105,1⟩) (plan := plan68_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
