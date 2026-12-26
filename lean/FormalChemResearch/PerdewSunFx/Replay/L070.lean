module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F041

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan4_49 : Plan := (.curve 91)
theorem leaf4_49 : check true plan4_49 ⟨283065188352,351583338496,1089445298176,1099511627776⟩ base4_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
