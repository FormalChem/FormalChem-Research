module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F102
public import FormalChemResearch.PerdewSunFx.Replay.F103

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan13_9 : Plan := (.curve 247)
theorem leaf13_9 : check false plan13_9 ⟨823358652416,869059788800,331383570432,370776473600⟩ base13_9 = true := by
  decide +kernel

@[expose] def plan13_10 : Plan := (.curve 248)
theorem leaf13_10 : check false plan13_10 ⟨823358652416,869059788800,370776473600,411041792000⟩ base13_10 = true := by
  decide +kernel

@[expose] def plan13_11 : Plan := (.curve 249)
theorem leaf13_11 : check false plan13_11 ⟨823358652416,869059788800,411041792000,452313743360⟩ base13_11 = true := by
  decide +kernel

@[expose] def plan13_12 : Plan := (.branch false (.curve 327) (.curve 361))
theorem leaf13_12 : check false plan13_12 ⟨823358652416,869059788800,452313743360,494726545408⟩ base13_12 = true := by
  decide +kernel

@[expose] def plan13_13 : Plan := (.curve 250)
theorem leaf13_13 : check false plan13_13 ⟨823358652416,869059788800,494726545408,538414415872⟩ base13_13 = true := by
  decide +kernel

@[expose] def plan13_14 : Plan := (.curve 251)
theorem leaf13_14 : check false plan13_14 ⟨823358652416,869059788800,538414415872,583511572480⟩ base13_14 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
