module

public import FormalChemResearch.RefinedBMV.Tail.Special23.Terms
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special23
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan6_13 : ℕ → ℕ → Cut
  | 6,13 => ⟨1,0,0,true⟩
  | 6,14 => ⟨1,0,0,true⟩
  | 6,15 => ⟨1,1,1,true⟩
  | 6,16 => ⟨1,1,1,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect6_13 : Area rates10 panel23Y panel23 (tailMoves (moves 2 3)) 6 13 7 17 := by
  apply sparse_area same (f := ⟨476,44,1⟩) (plan := plan6_13) (m := 1) (n := 4)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special23
