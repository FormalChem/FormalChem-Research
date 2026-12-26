module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F026
public import FormalChemResearch.PerdewSunFx.Replay.F027
public import FormalChemResearch.PerdewSunFx.Replay.F028

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan3_8 : Plan := (.branch true (.curve 386) (.curve 422))
theorem leaf3_8 : check false plan3_8 ⟨213339078656,283065188352,292728864768,331383570432⟩ base3_8 = true := by
  decide +kernel

@[expose] def plan3_9 : Plan := (.branch true (.curve 387) (.curve 423))
theorem leaf3_9 : check false plan3_9 ⟨213339078656,283065188352,331383570432,370776473600⟩ base3_9 = true := by
  decide +kernel

@[expose] def plan3_10 : Plan := (.branch true (.branch false (.curve 461) (.curve 482)) (.curve 424))
theorem leaf3_10 : check false plan3_10 ⟨213339078656,283065188352,370776473600,411041792000⟩ base3_10 = true := by
  decide +kernel

@[expose] def plan3_11 : Plan := (.curve 49)
theorem leaf3_11 : check false plan3_11 ⟨213339078656,283065188352,411041792000,452313743360⟩ base3_11 = true := by
  decide +kernel

@[expose] def plan3_12 : Plan := (.curve 50)
theorem leaf3_12 : check false plan3_12 ⟨213339078656,283065188352,452313743360,494726545408⟩ base3_12 = true := by
  decide +kernel

@[expose] def plan3_13 : Plan := (.curve 51)
theorem leaf3_13 : check false plan3_13 ⟨213339078656,283065188352,494726545408,538414415872⟩ base3_13 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
