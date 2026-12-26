module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F114

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan15_16 : Plan := (.branch false (.branch false (.pay 333495973) (.branch true .plain (.curve 777))) (.branch false (.branch true (.curve 705) (.curve 761)) (.curve 476)))
theorem leaf15_16 : check false plan15_16 ⟨911069937664,949187772416,630152232960,678604832768⟩ base15_16 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
