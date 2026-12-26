module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F072
public import FormalChemResearch.PerdewSunFx.Replay.F073

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan8_45 : Plan := (.branch false (.curve 315) (.branch true (.branch false (.curve 614) (.curve 657)) (.curve 568)))
theorem leaf8_45 : check true plan8_45 ⟨547071459328,607939198976,836914642944,894896701440⟩ base8_45 = true := by
  decide +kernel

@[expose] def plan8_46 : Plan := (.curve 166)
theorem leaf8_46 : check true plan8_46 ⟨547071459328,607939198976,894896701440,956032876544⟩ base8_46 = true := by
  decide +kernel

@[expose] def plan8_47 : Plan := (.curve 167)
theorem leaf8_47 : check true plan8_47 ⟨547071459328,607939198976,956032876544,1020725821440⟩ base8_47 = true := by
  decide +kernel

@[expose] def plan8_48 : Plan := (.curve 168)
theorem leaf8_48 : check true plan8_48 ⟨547071459328,607939198976,1020725821440,1089445298176⟩ base8_48 = true := by
  decide +kernel

@[expose] def plan8_49 : Plan := (.curve 169)
theorem leaf8_49 : check true plan8_49 ⟨547071459328,607939198976,1089445298176,1099511627776⟩ base8_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
