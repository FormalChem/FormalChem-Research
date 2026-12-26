module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F072

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan8_44 : Plan := (.branch false (.branch true (.curve 503) (.branch false (.curve 634) (.branch true (.curve 1028) (.curve 1136)))) (.branch true .plain (.branch false (.branch true (.curve 982) (.curve 1092)) (.curve 680))))
theorem leaf8_44 : check true plan8_44 ⟨547071459328,607939198976,781751156736,836914642944⟩ base8_44 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
