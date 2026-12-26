module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F115

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan16_1 : Plan := (.branch true (.branch true (.branch false (.branch true (.branch false (.branch true (.curve 1711) (.curve 1806)) (.curve 1307)) (.curve 1081)) (.curve 669)) (.curve 591)) (.curve 442))
theorem leaf16_1 : check false plan16_1 ⟨949187772416,983346184192,35769024512,71605157888⟩ base16_1 = true := by
  decide +kernel

@[expose] def plan16_2 : Plan := (.curve 280)
theorem leaf16_2 : check false plan16_2 ⟨949187772416,983346184192,71605157888,107575508992⟩ base16_2 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
