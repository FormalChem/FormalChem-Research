module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F112
public import FormalChemResearch.PerdewSunFx.Replay.F113

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan15_7 : Plan := (.branch false (.curve 331) (.curve 368))
theorem leaf15_7 : check false plan15_7 ⟨911069937664,949187772416,254745247744,292728864768⟩ base15_7 = true := by
  decide +kernel

@[expose] def plan15_8 : Plan := (.branch false (.branch true (.curve 508) (.pay 2584315785)) (.curve 369))
theorem leaf15_8 : check false plan15_8 ⟨911069937664,949187772416,292728864768,331383570432⟩ base15_8 = true := by
  decide +kernel

@[expose] def plan15_9 : Plan := (.curve 274)
theorem leaf15_9 : check false plan15_9 ⟨911069937664,949187772416,331383570432,370776473600⟩ base15_9 = true := by
  decide +kernel

@[expose] def plan15_10 : Plan := (.curve 275)
theorem leaf15_10 : check false plan15_10 ⟨911069937664,949187772416,370776473600,411041792000⟩ base15_10 = true := by
  decide +kernel

@[expose] def plan15_11 : Plan := (.curve 276)
theorem leaf15_11 : check false plan15_11 ⟨911069937664,949187772416,411041792000,452313743360⟩ base15_11 = true := by
  decide +kernel

@[expose] def plan15_12 : Plan := (.curve 277)
theorem leaf15_12 : check false plan15_12 ⟨911069937664,949187772416,452313743360,494726545408⟩ base15_12 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
