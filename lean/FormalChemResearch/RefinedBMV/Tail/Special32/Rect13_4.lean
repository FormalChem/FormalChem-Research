module

public import FormalChemResearch.RefinedBMV.Tail.Special32.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special32
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan13_4 : ℕ → ℕ → Cut
  | 13,6 => ⟨1,1,1,false⟩
  | 13,7 => ⟨1,1,1,false⟩
  | 13,8 => ⟨1,1,1,false⟩
  | 14,6 => ⟨1,1,1,false⟩
  | 14,7 => ⟨1,1,1,false⟩
  | 14,8 => ⟨1,1,1,false⟩
  | 15,6 => ⟨1,2,2,false⟩
  | 15,7 => ⟨1,2,2,false⟩
  | 15,8 => ⟨1,1,1,false⟩
  | 16,6 => ⟨1,2,2,false⟩
  | 16,7 => ⟨1,2,2,false⟩
  | 16,8 => ⟨1,1,1,false⟩
  | 17,6 => ⟨1,2,2,false⟩
  | 17,7 => ⟨1,2,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect13_4 : Area rates6 panel32Y panel32 (tailMoves (moves 3 2)) 13 4 18 12 := by
  apply area_sound same (f := ⟨530,50,1⟩) (plan := plan13_4) (m := 5) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special32
