module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F061
public import FormalChemResearch.PerdewSunFx.Replay.F062

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan7_13 : Plan := (.curve 135)
theorem leaf7_13 : check false plan7_13 ⟨483854909440,547071459328,494726545408,538414415872⟩ base7_13 = true := by
  decide +kernel

@[expose] def plan7_14 : Plan := (.curve 136)
theorem leaf7_14 : check false plan7_14 ⟨483854909440,547071459328,538414415872,583511572480⟩ base7_14 = true := by
  decide +kernel

@[expose] def plan7_15 : Plan := (.curve 137)
theorem leaf7_15 : check false plan7_15 ⟨483854909440,547071459328,583511572480,630152232960⟩ base7_15 = true := by
  decide +kernel

@[expose] def plan7_16 : Plan := (.curve 138)
theorem leaf7_16 : check false plan7_16 ⟨483854909440,547071459328,630152232960,678604832768⟩ base7_16 = true := by
  decide +kernel

@[expose] def plan7_17 : Plan := (.curve 139)
theorem leaf7_17 : check false plan7_17 ⟨483854909440,547071459328,678604832768,729070698496⟩ base7_17 = true := by
  decide +kernel

@[expose] def plan7_18 : Plan := (.curve 140)
theorem leaf7_18 : check false plan7_18 ⟨483854909440,547071459328,729070698496,781751156736⟩ base7_18 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
