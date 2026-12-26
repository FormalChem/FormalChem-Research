module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F049

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan5_49 : Plan := (.curve 110)
theorem leaf5_49 : check true plan5_49 ⟨351583338496,418625093632,1089445298176,1099511627776⟩ base5_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
