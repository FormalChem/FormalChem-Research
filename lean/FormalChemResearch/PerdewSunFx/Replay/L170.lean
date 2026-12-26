module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F115

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan15_17 : Plan := (.branch false (.branch false (.branch true (.curve 702) (.curve 758)) (.branch true (.curve 719) .plain)) .plain)
theorem leaf15_17 : check false plan15_17 ⟨911069937664,949187772416,678604832768,729070698496⟩ base15_17 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
