module

public import FormalChemResearch.RefinedBMV.Tail.Special25.Terms8
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special25
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan6_13 : ℕ → ℕ → Cut
  | 6,13 => ⟨1,1,1,true⟩
  | 6,14 => ⟨1,0,0,true⟩
  | 6,15 => ⟨1,1,1,true⟩
  | 6,16 => ⟨1,1,1,true⟩
  | 6,17 => ⟨1,1,1,true⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect6_13 : Area rates11 panel25Y panel25 (tailMoves (moves 2 5)) 6 13 7 18 := by
  apply sparse_area same (f := ⟨485,45,1⟩) (plan := plan6_13) (m := 1) (n := 5)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special25
