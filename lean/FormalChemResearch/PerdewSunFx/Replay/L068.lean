module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F039

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan4_42 : Plan := (.branch false (.branch true (.branch false (.branch true (.curve 959) (.curve 1067)) (.branch true (.curve 1003) (.curve 1110))) (.curve 552)) (.branch true (.branch false (.branch true (.curve 960) .plain) (.branch true .plain (.curve 1111))) (.curve 562)))
theorem leaf4_42 : check true plan4_42 ⟨283065188352,351583338496,678604832768,729070698496⟩ base4_42 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
