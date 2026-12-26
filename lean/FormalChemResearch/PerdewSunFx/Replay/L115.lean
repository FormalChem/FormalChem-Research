module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F068
public import FormalChemResearch.PerdewSunFx.Replay.F069

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan8_10 : Plan := (.branch false (.branch true (.curve 502) (.curve 555)) (.curve 346))
theorem leaf8_10 : check false plan8_10 ⟨547071459328,607939198976,370776473600,411041792000⟩ base8_10 = true := by
  decide +kernel

@[expose] def plan8_11 : Plan := (.branch false (.curve 312) (.branch true (.curve 513) (.curve 567)))
theorem leaf8_11 : check false plan8_11 ⟨547071459328,607939198976,411041792000,452313743360⟩ base8_11 = true := by
  decide +kernel

@[expose] def plan8_12 : Plan := (.branch false (.curve 313) (.curve 347))
theorem leaf8_12 : check false plan8_12 ⟨547071459328,607939198976,452313743360,494726545408⟩ base8_12 = true := by
  decide +kernel

@[expose] def plan8_13 : Plan := (.curve 156)
theorem leaf8_13 : check false plan8_13 ⟨547071459328,607939198976,494726545408,538414415872⟩ base8_13 = true := by
  decide +kernel

@[expose] def plan8_14 : Plan := (.curve 157)
theorem leaf8_14 : check false plan8_14 ⟨547071459328,607939198976,538414415872,583511572480⟩ base8_14 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
