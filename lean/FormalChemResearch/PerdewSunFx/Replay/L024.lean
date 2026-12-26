module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F010
public import FormalChemResearch.PerdewSunFx.Replay.F011

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan1_9 : Plan := (.branch true (.curve 377) (.curve 411))
theorem leaf1_9 : check false plan1_9 ⟨71538049024,142740553728,331383570432,370776473600⟩ base1_9 = true := by
  decide +kernel

@[expose] def plan1_10 : Plan := (.branch true (.curve 378) (.curve 412))
theorem leaf1_10 : check false plan1_10 ⟨71538049024,142740553728,370776473600,411041792000⟩ base1_10 = true := by
  decide +kernel

@[expose] def plan1_11 : Plan := (.branch true (.curve 379) (.curve 413))
theorem leaf1_11 : check false plan1_11 ⟨71538049024,142740553728,411041792000,452313743360⟩ base1_11 = true := by
  decide +kernel

@[expose] def plan1_12 : Plan := (.branch true (.curve 380) (.curve 414))
theorem leaf1_12 : check false plan1_12 ⟨71538049024,142740553728,452313743360,494726545408⟩ base1_12 = true := by
  decide +kernel

@[expose] def plan1_13 : Plan := (.branch true (.curve 381) (.curve 415))
theorem leaf1_13 : check false plan1_13 ⟨71538049024,142740553728,494726545408,538414415872⟩ base1_13 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
