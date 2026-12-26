module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F018
public import FormalChemResearch.PerdewSunFx.Replay.F019
public import FormalChemResearch.PerdewSunFx.Replay.F020

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan2_9 : Plan := (.branch true (.curve 383) (.curve 418))
theorem leaf2_9 : check false plan2_9 ⟨142740553728,213339078656,331383570432,370776473600⟩ base2_9 = true := by
  decide +kernel

@[expose] def plan2_10 : Plan := (.branch true (.curve 384) (.curve 419))
theorem leaf2_10 : check false plan2_10 ⟨142740553728,213339078656,370776473600,411041792000⟩ base2_10 = true := by
  decide +kernel

@[expose] def plan2_11 : Plan := (.curve 33)
theorem leaf2_11 : check false plan2_11 ⟨142740553728,213339078656,411041792000,452313743360⟩ base2_11 = true := by
  decide +kernel

@[expose] def plan2_12 : Plan := (.curve 34)
theorem leaf2_12 : check false plan2_12 ⟨142740553728,213339078656,452313743360,494726545408⟩ base2_12 = true := by
  decide +kernel

@[expose] def plan2_13 : Plan := (.curve 35)
theorem leaf2_13 : check false plan2_13 ⟨142740553728,213339078656,494726545408,538414415872⟩ base2_13 = true := by
  decide +kernel

@[expose] def plan2_14 : Plan := (.branch true (.curve 385) (.curve 420))
theorem leaf2_14 : check false plan2_14 ⟨142740553728,213339078656,538414415872,583511572480⟩ base2_14 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
