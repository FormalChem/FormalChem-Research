module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F051
public import FormalChemResearch.PerdewSunFx.Replay.F052

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan6_6 : Plan := (.curve 111)
theorem leaf6_6 : check false plan6_6 ⟨418625093632,483854909440,217298501632,254745247744⟩ base6_6 = true := by
  decide +kernel

@[expose] def plan6_7 : Plan := (.branch true (.curve 393) (.curve 431))
theorem leaf6_7 : check false plan6_7 ⟨418625093632,483854909440,254745247744,292728864768⟩ base6_7 = true := by
  decide +kernel

@[expose] def plan6_8 : Plan := (.curve 112)
theorem leaf6_8 : check false plan6_8 ⟨418625093632,483854909440,292728864768,331383570432⟩ base6_8 = true := by
  decide +kernel

@[expose] def plan6_9 : Plan := (.curve 113)
theorem leaf6_9 : check false plan6_9 ⟨418625093632,483854909440,331383570432,370776473600⟩ base6_9 = true := by
  decide +kernel

@[expose] def plan6_10 : Plan := (.branch true (.curve 394) (.curve 432))
theorem leaf6_10 : check false plan6_10 ⟨418625093632,483854909440,370776473600,411041792000⟩ base6_10 = true := by
  decide +kernel

@[expose] def plan6_11 : Plan := (.curve 114)
theorem leaf6_11 : check false plan6_11 ⟨418625093632,483854909440,411041792000,452313743360⟩ base6_11 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
