module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F107
public import FormalChemResearch.PerdewSunFx.Replay.F108
public import FormalChemResearch.PerdewSunFx.Replay.F109

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan14_8 : Plan := (.curve 262)
theorem leaf14_8 : check false plan14_8 ⟨869059788800,911069937664,292728864768,331383570432⟩ base14_8 = true := by
  decide +kernel

@[expose] def plan14_9 : Plan := (.curve 263)
theorem leaf14_9 : check false plan14_9 ⟨869059788800,911069937664,331383570432,370776473600⟩ base14_9 = true := by
  decide +kernel

@[expose] def plan14_10 : Plan := (.branch false (.branch true (.curve 507) (.pay 1544875316)) (.curve 366))
theorem leaf14_10 : check false plan14_10 ⟨869059788800,911069937664,370776473600,411041792000⟩ base14_10 = true := by
  decide +kernel

@[expose] def plan14_12 : Plan := (.curve 264)
theorem leaf14_12 : check false plan14_12 ⟨869059788800,911069937664,452313743360,494726545408⟩ base14_12 = true := by
  decide +kernel

@[expose] def plan14_13 : Plan := (.curve 265)
theorem leaf14_13 : check false plan14_13 ⟨869059788800,911069937664,494726545408,538414415872⟩ base14_13 = true := by
  decide +kernel

@[expose] def plan14_14 : Plan := (.curve 266)
theorem leaf14_14 : check false plan14_14 ⟨869059788800,911069937664,538414415872,583511572480⟩ base14_14 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
