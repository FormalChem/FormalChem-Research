module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Ranges

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters MorseAnd2DLJ.Pilot
namespace Pure3DLJ7.Replay
noncomputable section
set_option maxRecDepth 32768

theorem one (X : Config 7) : 0 ≤ eval X ⟨1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by norm_num [eval]

end
end Pure3DLJ7.Replay
