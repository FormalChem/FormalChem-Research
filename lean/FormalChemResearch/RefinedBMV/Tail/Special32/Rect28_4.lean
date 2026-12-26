module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan28_4 : ℕ → ℕ → Cut
  | 28,6 => ⟨1,7,5,false⟩
  | 28,7 => ⟨1,1,1,false⟩
  | 29,6 => ⟨1,7,5,false⟩
  | 29,7 => ⟨1,1,1,false⟩
  | 30,6 => ⟨1,7,5,false⟩
  | 31,6 => ⟨1,7,5,false⟩
  | 32,6 => ⟨1,7,5,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect28_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 28 4 33 12 := by
  apply area_sound same (f := ⟨665,65,1⟩) (plan := plan28_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
