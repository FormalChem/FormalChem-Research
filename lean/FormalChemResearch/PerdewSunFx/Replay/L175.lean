module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F118

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan16_13 : Plan := (.branch false (.curve 334) (.branch false (.branch true (.curve 706) (.curve 762)) (.curve 478)))
theorem leaf16_13 : check false plan16_13 ⟨949187772416,983346184192,494726545408,538414415872⟩ base16_13 = true := by
  decide +kernel

@[expose] def plan16_14 : Plan := (.branch false (.branch false (.curve 452) (.branch true (.curve 720) (.curve 778))) .plain)
theorem leaf16_14 : check false plan16_14 ⟨949187772416,983346184192,538414415872,583511572480⟩ base16_14 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
