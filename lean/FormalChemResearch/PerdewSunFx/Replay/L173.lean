module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F116

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan16_3 : Plan := (.branch true (.branch false (.curve 465) (.branch true (.curve 726) (.pay 28057942416))) (.branch false (.branch true (.branch false (.curve 828) (.curve 897)) (.pay 40707086238)) (.curve 495)))
theorem leaf16_3 : check false plan16_3 ⟨949187772416,983346184192,107575508992,143814295552⟩ base16_3 = true := by
  decide +kernel

@[expose] def plan16_4 : Plan := (.curve 281)
theorem leaf16_4 : check false plan16_4 ⟨949187772416,983346184192,143814295552,180388626432⟩ base16_4 = true := by
  decide +kernel

@[expose] def plan16_5 : Plan := (.curve 282)
theorem leaf16_5 : check false plan16_5 ⟨949187772416,983346184192,180388626432,217298501632⟩ base16_5 = true := by
  decide +kernel

@[expose] def plan16_6 : Plan := (.curve 283)
theorem leaf16_6 : check false plan16_6 ⟨949187772416,983346184192,217298501632,254745247744⟩ base16_6 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
