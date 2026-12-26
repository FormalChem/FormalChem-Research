module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F120
public import FormalChemResearch.PerdewSunFx.Replay.F121

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan17_9 : Plan := (.curve 292)
theorem leaf17_9 : check false plan17_9 ⟨983346184192,1013343846400,331383570432,370776473600⟩ base17_9 = true := by
  decide +kernel

@[expose] def plan17_10 : Plan := (.branch false (.curve 335) (.branch false (.curve 458) (.curve 479)))
theorem leaf17_10 : check false plan17_10 ⟨983346184192,1013343846400,370776473600,411041792000⟩ base17_10 = true := by
  decide +kernel

@[expose] def plan17_11 : Plan := (.branch false (.branch false (.curve 454) (.curve 473)) (.curve 370))
theorem leaf17_11 : check false plan17_11 ⟨983346184192,1013343846400,411041792000,452313743360⟩ base17_11 = true := by
  decide +kernel

@[expose] def plan17_12 : Plan := (.branch false (.branch false (.curve 455) .plain) .plain)
theorem leaf17_12 : check false plan17_12 ⟨983346184192,1013343846400,452313743360,494726545408⟩ base17_12 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
