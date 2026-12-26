module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F065

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan7_49 : Plan := (.curve 151)
theorem leaf7_49 : check true plan7_49 ⟨483854909440,547071459328,1089445298176,1099511627776⟩ base7_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
