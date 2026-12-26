module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F069
public import FormalChemResearch.PerdewSunFx.Replay.F070
public import FormalChemResearch.PerdewSunFx.Replay.F071

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan8_15 : Plan := (.curve 158)
theorem leaf8_15 : check false plan8_15 ⟨547071459328,607939198976,583511572480,630152232960⟩ base8_15 = true := by
  decide +kernel

@[expose] def plan8_16 : Plan := (.curve 159)
theorem leaf8_16 : check false plan8_16 ⟨547071459328,607939198976,630152232960,678604832768⟩ base8_16 = true := by
  decide +kernel

@[expose] def plan8_17 : Plan := (.curve 160)
theorem leaf8_17 : check false plan8_17 ⟨547071459328,607939198976,678604832768,729070698496⟩ base8_17 = true := by
  decide +kernel

@[expose] def plan8_18 : Plan := (.curve 161)
theorem leaf8_18 : check false plan8_18 ⟨547071459328,607939198976,729070698496,781751156736⟩ base8_18 = true := by
  decide +kernel

@[expose] def plan8_19 : Plan := (.curve 162)
theorem leaf8_19 : check false plan8_19 ⟨547071459328,607939198976,781751156736,836914642944⟩ base8_19 = true := by
  decide +kernel

@[expose] def plan8_20 : Plan := (.curve 163)
theorem leaf8_20 : check false plan8_20 ⟨547071459328,607939198976,836914642944,894896701440⟩ base8_20 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
