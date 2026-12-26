module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F064

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan7_43 : Plan := (.branch false (.branch true .plain (.branch false (.branch true (.curve 980) .plain) (.branch true (.curve 1027) (.curve 1135)))) (.branch true .plain (.curve 565)))
theorem leaf7_43 : check true plan7_43 ⟨483854909440,547071459328,729070698496,781751156736⟩ base7_43 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
