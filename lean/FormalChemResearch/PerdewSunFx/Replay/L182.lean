module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F123

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan18_7 : Plan := (.branch false (.pay 2076921475) (.curve 371))
theorem leaf18_7 : check false plan18_7 ⟨1013343846400,1039046541312,254745247744,292728864768⟩ base18_7 = true := by
  decide +kernel

@[expose] def plan18_8 : Plan := (.branch false (.curve 336) (.curve 372))
theorem leaf18_8 : check false plan18_8 ⟨1013343846400,1039046541312,292728864768,331383570432⟩ base18_8 = true := by
  decide +kernel

@[expose] def plan18_9 : Plan := (.branch false (.curve 337) .plain)
theorem leaf18_9 : check false plan18_9 ⟨1013343846400,1039046541312,331383570432,370776473600⟩ base18_9 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
