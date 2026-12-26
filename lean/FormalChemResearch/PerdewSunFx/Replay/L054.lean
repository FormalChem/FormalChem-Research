module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F031

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan3_41 : Plan := (.branch false (.branch true .plain (.branch false (.branch true (.curve 979) .plain) (.branch true (.curve 1025) (.curve 1133)))) (.branch true .plain (.branch false (.branch true .plain (.curve 1091)) (.branch true .plain (.curve 1138)))))
theorem leaf3_41 : check true plan3_41 ⟨213339078656,283065188352,630152232960,678604832768⟩ base3_41 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
