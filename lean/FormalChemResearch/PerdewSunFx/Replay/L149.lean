module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F096
public import FormalChemResearch.PerdewSunFx.Replay.F097

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan12_9 : Plan := (.branch false (.curve 325) (.curve 357))
theorem leaf12_9 : check false plan12_9 ⟨774167855104,823358652416,331383570432,370776473600⟩ base12_9 = true := by
  decide +kernel

@[expose] def plan12_10 : Plan := (.curve 230)
theorem leaf12_10 : check false plan12_10 ⟨774167855104,823358652416,370776473600,411041792000⟩ base12_10 = true := by
  decide +kernel

@[expose] def plan12_11 : Plan := (.curve 231)
theorem leaf12_11 : check false plan12_11 ⟨774167855104,823358652416,411041792000,452313743360⟩ base12_11 = true := by
  decide +kernel

@[expose] def plan12_12 : Plan := (.curve 232)
theorem leaf12_12 : check false plan12_12 ⟨774167855104,823358652416,452313743360,494726545408⟩ base12_12 = true := by
  decide +kernel

@[expose] def plan12_13 : Plan := (.curve 233)
theorem leaf12_13 : check false plan12_13 ⟨774167855104,823358652416,494726545408,538414415872⟩ base12_13 = true := by
  decide +kernel

@[expose] def plan12_14 : Plan := (.branch false (.curve 326) (.curve 358))
theorem leaf12_14 : check false plan12_14 ⟨774167855104,823358652416,538414415872,583511572480⟩ base12_14 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
