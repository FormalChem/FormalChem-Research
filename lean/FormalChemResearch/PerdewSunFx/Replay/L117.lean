module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F071

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan8_21 : Plan := (.branch false (.curve 314) (.curve 348))
theorem leaf8_21 : check false plan8_21 ⟨547071459328,607939198976,894896701440,956032876544⟩ base8_21 = true := by
  decide +kernel

@[expose] def plan8_22 : Plan := (.curve 164)
theorem leaf8_22 : check false plan8_22 ⟨547071459328,607939198976,956032876544,1020725821440⟩ base8_22 = true := by
  decide +kernel

@[expose] def plan8_23 : Plan := (.curve 165)
theorem leaf8_23 : check false plan8_23 ⟨547071459328,607939198976,1020725821440,1089445298176⟩ base8_23 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
