module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F059

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan7_5 : Plan := (.branch true (.branch false (.branch true (.branch false (.curve 824) (.branch true (.branch false (.curve 1589) (.curve 1657)) (.curve 1532))) (.curve 764)) (.curve 485)) (.curve 433))
theorem leaf7_5 : check false plan7_5 ⟨483854909440,547071459328,180388626432,217298501632⟩ base7_5 = true := by
  decide +kernel

@[expose] def plan7_6 : Plan := (.branch true (.curve 395) (.curve 434))
theorem leaf7_6 : check false plan7_6 ⟨483854909440,547071459328,217298501632,254745247744⟩ base7_6 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
