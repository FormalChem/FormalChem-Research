module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F059
public import FormalChemResearch.PerdewSunFx.Replay.F060
public import FormalChemResearch.PerdewSunFx.Replay.F061

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan7_7 : Plan := (.branch true (.curve 396) (.curve 435))
theorem leaf7_7 : check false plan7_7 ⟨483854909440,547071459328,254745247744,292728864768⟩ base7_7 = true := by
  decide +kernel

@[expose] def plan7_8 : Plan := (.curve 132)
theorem leaf7_8 : check false plan7_8 ⟨483854909440,547071459328,292728864768,331383570432⟩ base7_8 = true := by
  decide +kernel

@[expose] def plan7_9 : Plan := (.curve 133)
theorem leaf7_9 : check false plan7_9 ⟨483854909440,547071459328,331383570432,370776473600⟩ base7_9 = true := by
  decide +kernel

@[expose] def plan7_10 : Plan := (.branch false (.curve 310) (.curve 344))
theorem leaf7_10 : check false plan7_10 ⟨483854909440,547071459328,370776473600,411041792000⟩ base7_10 = true := by
  decide +kernel

@[expose] def plan7_11 : Plan := (.curve 134)
theorem leaf7_11 : check false plan7_11 ⟨483854909440,547071459328,411041792000,452313743360⟩ base7_11 = true := by
  decide +kernel

@[expose] def plan7_12 : Plan := (.branch false (.curve 311) (.curve 345))
theorem leaf7_12 : check false plan7_12 ⟨483854909440,547071459328,452313743360,494726545408⟩ base7_12 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
