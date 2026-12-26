module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Gram

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel MorseAnd2DLJ.Pilot
namespace Pure3DLJ8.Replay
noncomputable section
set_option maxRecDepth 32768

structure Ordered (X : Config 8) : Prop where
  pair0 : (sqDist X 0 3) ≤ (sqDist X 0 2)
  pair1 : (sqDist X 0 6) ≤ (sqDist X 0 5)
  pair2 : (sqDist X 0 7) ≤ (sqDist X 0 5)
  pair3 : (sqDist X 0 7) ≤ (sqDist X 0 6)

theorem one (X : Config 8) : 0 ≤ eval X ⟨1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]

theorem ord0 (X : Config 8) (h : Ordered X) : 0 ≤ eval X ⟨0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.pair0]

theorem ord1 (X : Config 8) (h : Ordered X) : 0 ≤ eval X ⟨0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.pair1]

theorem ord2 (X : Config 8) (h : Ordered X) : 0 ≤ eval X ⟨0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.pair2]

theorem ord3 (X : Config 8) (h : Ordered X) : 0 ≤ eval X ⟨0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.pair3]


end
end Pure3DLJ8.Replay
