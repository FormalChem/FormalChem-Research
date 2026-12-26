module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F066

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan8_1 : Plan := (.branch true (.branch true (.curve 522) (.branch true (.curve 745) (.curve 815))) (.branch true (.branch true (.branch false (.curve 845) (.curve 917)) (.curve 804)) (.branch true (.curve 755) (.curve 819))))
theorem leaf8_1 : check false plan8_1 ⟨547071459328,607939198976,35769024512,71605157888⟩ base8_1 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
