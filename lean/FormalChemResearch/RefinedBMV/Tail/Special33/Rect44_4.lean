module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan44_4 : ℕ → ℕ → Cut
  | 44,6 => ⟨32,1,1,false⟩
  | 44,7 => ⟨32,1,1,false⟩
  | 44,8 => ⟨1,4,3,false⟩
  | 45,6 => ⟨32,1,1,false⟩
  | 45,7 => ⟨32,1,1,false⟩
  | 45,8 => ⟨1,4,3,false⟩
  | 46,6 => ⟨32,1,1,false⟩
  | 46,7 => ⟨32,1,1,false⟩
  | 46,8 => ⟨1,4,3,false⟩
  | 47,6 => ⟨32,1,1,false⟩
  | 47,7 => ⟨32,1,1,false⟩
  | 47,8 => ⟨1,5,4,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect44_4 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 44 4 48 12 := by
  apply area_sound same (f := ⟨800,80,1⟩) (plan := plan44_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
