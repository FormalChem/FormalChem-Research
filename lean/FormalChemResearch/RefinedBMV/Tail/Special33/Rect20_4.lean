module

public import FormalChemResearch.RefinedBMV.Tail.Special33.Terms2
public import FormalChemResearch.RefinedBMV.Tail.Area

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep.Special33
open Newton Radix

set_option maxHeartbeats 300000000
set_option maxRecDepth 32000
set_option Elab.async false

def plan20_4 : ℕ → ℕ → Cut
  | 20,6 => ⟨1,3,2,false⟩
  | 20,7 => ⟨1,2,2,false⟩
  | 21,6 => ⟨1,4,3,false⟩
  | 21,7 => ⟨1,2,2,false⟩
  | 22,6 => ⟨1,4,3,false⟩
  | 22,7 => ⟨1,2,2,false⟩
  | 23,6 => ⟨1,5,4,false⟩
  | 23,7 => ⟨1,2,2,false⟩
  | _,_ => ⟨1,0,0,false⟩

theorem rect20_4 : Area rates10 panel33Y panel33 (tailMoves (moves 3 3)) 20 4 24 12 := by
  apply area_sound same (f := ⟨584,56,1⟩) (plan := plan20_4) (m := 4) (n := 8)
  decide +kernel

end FormalChemResearch.RefinedBMV.Sweep.Special33
