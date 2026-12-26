module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F097
public import FormalChemResearch.PerdewSunFx.Replay.F098

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan12_15 : Plan := (.curve 234)
theorem leaf12_15 : check false plan12_15 ⟨774167855104,823358652416,583511572480,630152232960⟩ base12_15 = true := by
  decide +kernel

@[expose] def plan12_16 : Plan := (.curve 235)
theorem leaf12_16 : check false plan12_16 ⟨774167855104,823358652416,630152232960,678604832768⟩ base12_16 = true := by
  decide +kernel

@[expose] def plan12_17 : Plan := (.curve 236)
theorem leaf12_17 : check false plan12_17 ⟨774167855104,823358652416,678604832768,729070698496⟩ base12_17 = true := by
  decide +kernel

@[expose] def plan12_18 : Plan := (.curve 237)
theorem leaf12_18 : check false plan12_18 ⟨774167855104,823358652416,729070698496,781751156736⟩ base12_18 = true := by
  decide +kernel

@[expose] def plan12_19 : Plan := (.curve 238)
theorem leaf12_19 : check false plan12_19 ⟨774167855104,823358652416,781751156736,836914642944⟩ base12_19 = true := by
  decide +kernel

@[expose] def plan12_20 : Plan := (.curve 239)
theorem leaf12_20 : check false plan12_20 ⟨774167855104,823358652416,836914642944,894896701440⟩ base12_20 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
