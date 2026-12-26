module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F032
public import FormalChemResearch.PerdewSunFx.Replay.F033

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan3_48 : Plan := (.curve 68)
theorem leaf3_48 : check true plan3_48 ⟨213339078656,283065188352,1020725821440,1089445298176⟩ base3_48 = true := by
  decide +kernel

@[expose] def plan3_49 : Plan := (.curve 69)
theorem leaf3_49 : check true plan3_49 ⟨213339078656,283065188352,1089445298176,1099511627776⟩ base3_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
