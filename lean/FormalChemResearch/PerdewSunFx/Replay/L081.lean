module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F047

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan5_23 : Plan := (.curve 103)
theorem leaf5_23 : check false plan5_23 ⟨351583338496,418625093632,1020725821440,1089445298176⟩ base5_23 = true := by
  decide +kernel

@[expose] def plan5_24 : Plan := (.curve 104)
theorem leaf5_24 : check false plan5_24 ⟨351583338496,418625093632,1089445298176,1099511627776⟩ base5_24 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
