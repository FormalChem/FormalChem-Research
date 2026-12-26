module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F119
public import FormalChemResearch.PerdewSunFx.Replay.F120

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan17_1 : Plan := (.branch true (.curve 402) (.curve 443))
theorem leaf17_1 : check false plan17_1 ⟨983346184192,1013343846400,35769024512,71605157888⟩ base17_1 = true := by
  decide +kernel

@[expose] def plan17_2 : Plan := (.branch true (.curve 403) (.branch false (.branch true (.curve 717) (.curve 775)) (.curve 496)))
theorem leaf17_2 : check false plan17_2 ⟨983346184192,1013343846400,71605157888,107575508992⟩ base17_2 = true := by
  decide +kernel

@[expose] def plan17_3 : Plan := (.curve 288)
theorem leaf17_3 : check false plan17_3 ⟨983346184192,1013343846400,107575508992,143814295552⟩ base17_3 = true := by
  decide +kernel

@[expose] def plan17_4 : Plan := (.curve 289)
theorem leaf17_4 : check false plan17_4 ⟨983346184192,1013343846400,143814295552,180388626432⟩ base17_4 = true := by
  decide +kernel

@[expose] def plan17_5 : Plan := (.curve 290)
theorem leaf17_5 : check false plan17_5 ⟨983346184192,1013343846400,180388626432,217298501632⟩ base17_5 = true := by
  decide +kernel

@[expose] def plan17_8 : Plan := (.curve 291)
theorem leaf17_8 : check false plan17_8 ⟨983346184192,1013343846400,292728864768,331383570432⟩ base17_8 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
