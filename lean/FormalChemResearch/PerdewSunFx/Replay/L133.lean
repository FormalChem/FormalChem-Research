module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F082
public import FormalChemResearch.PerdewSunFx.Replay.F083

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan10_7 : Plan := (.curve 193)
theorem leaf10_7 : check false plan10_7 ⟨666256801792,721755832320,254745247744,292728864768⟩ base10_7 = true := by
  decide +kernel

@[expose] def plan10_8 : Plan := (.curve 194)
theorem leaf10_8 : check false plan10_8 ⟨666256801792,721755832320,292728864768,331383570432⟩ base10_8 = true := by
  decide +kernel

@[expose] def plan10_9 : Plan := (.branch false (.curve 319) (.curve 351))
theorem leaf10_9 : check false plan10_9 ⟨666256801792,721755832320,331383570432,370776473600⟩ base10_9 = true := by
  decide +kernel

@[expose] def plan10_10 : Plan := (.curve 195)
theorem leaf10_10 : check false plan10_10 ⟨666256801792,721755832320,370776473600,411041792000⟩ base10_10 = true := by
  decide +kernel

@[expose] def plan10_11 : Plan := (.curve 196)
theorem leaf10_11 : check false plan10_11 ⟨666256801792,721755832320,411041792000,452313743360⟩ base10_11 = true := by
  decide +kernel

@[expose] def plan10_12 : Plan := (.branch false (.curve 320) (.curve 352))
theorem leaf10_12 : check false plan10_12 ⟨666256801792,721755832320,452313743360,494726545408⟩ base10_12 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
