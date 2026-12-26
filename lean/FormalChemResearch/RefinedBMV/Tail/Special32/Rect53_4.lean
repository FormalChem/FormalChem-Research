module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan53_4 : ℕ → ℕ → Cut
  | 53,6 => ⟨32,1,1,false⟩
  | 54,6 => ⟨32,1,1,false⟩
  | 55,6 => ⟨32,1,1,false⟩
  | 56,6 => ⟨32,1,1,false⟩
  | 57,6 => ⟨32,1,1,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect53_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 53 4 58 12 := by
  apply area_sound same (f := ⟨890,90,1⟩) (plan := plan53_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
