module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F117
public import FormalChemResearch.PerdewSunFx.Replay.F118

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan16_7 : Plan := (.curve 284)
theorem leaf16_7 : check false plan16_7 ⟨949187772416,983346184192,254745247744,292728864768⟩ base16_7 = true := by
  decide +kernel

@[expose] def plan16_8 : Plan := (.curve 285)
theorem leaf16_8 : check false plan16_8 ⟨949187772416,983346184192,292728864768,331383570432⟩ base16_8 = true := by
  decide +kernel

@[expose] def plan16_10 : Plan := (.curve 286)
theorem leaf16_10 : check false plan16_10 ⟨949187772416,983346184192,370776473600,411041792000⟩ base16_10 = true := by
  decide +kernel

@[expose] def plan16_11 : Plan := (.curve 287)
theorem leaf16_11 : check false plan16_11 ⟨949187772416,983346184192,411041792000,452313743360⟩ base16_11 = true := by
  decide +kernel

@[expose] def plan16_12 : Plan := (.branch false (.curve 333) (.branch false (.pay 668056906) (.curve 477)))
theorem leaf16_12 : check false plan16_12 ⟨949187772416,983346184192,452313743360,494726545408⟩ base16_12 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
