module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F067
public import FormalChemResearch.PerdewSunFx.Replay.F068

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan8_5 : Plan := (.curve 152)
theorem leaf8_5 : check false plan8_5 ⟨547071459328,607939198976,180388626432,217298501632⟩ base8_5 = true := by
  decide +kernel

@[expose] def plan8_6 : Plan := (.branch true (.curve 397) (.branch false (.branch true (.curve 716) (.curve 773)) (.curve 493)))
theorem leaf8_6 : check false plan8_6 ⟨547071459328,607939198976,217298501632,254745247744⟩ base8_6 = true := by
  decide +kernel

@[expose] def plan8_7 : Plan := (.curve 153)
theorem leaf8_7 : check false plan8_7 ⟨547071459328,607939198976,254745247744,292728864768⟩ base8_7 = true := by
  decide +kernel

@[expose] def plan8_8 : Plan := (.curve 154)
theorem leaf8_8 : check false plan8_8 ⟨547071459328,607939198976,292728864768,331383570432⟩ base8_8 = true := by
  decide +kernel

@[expose] def plan8_9 : Plan := (.curve 155)
theorem leaf8_9 : check false plan8_9 ⟨547071459328,607939198976,331383570432,370776473600⟩ base8_9 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
