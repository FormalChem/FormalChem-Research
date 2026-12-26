module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F100
public import FormalChemResearch.PerdewSunFx.Replay.F101
public import FormalChemResearch.PerdewSunFx.Replay.F102

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan13_3 : Plan := (.curve 242)
theorem leaf13_3 : check false plan13_3 ⟨823358652416,869059788800,107575508992,143814295552⟩ base13_3 = true := by
  decide +kernel

@[expose] def plan13_4 : Plan := (.curve 243)
theorem leaf13_4 : check false plan13_4 ⟨823358652416,869059788800,143814295552,180388626432⟩ base13_4 = true := by
  decide +kernel

@[expose] def plan13_5 : Plan := (.curve 244)
theorem leaf13_5 : check false plan13_5 ⟨823358652416,869059788800,180388626432,217298501632⟩ base13_5 = true := by
  decide +kernel

@[expose] def plan13_6 : Plan := (.branch false (.branch true (.curve 505) (.curve 557)) (.curve 360))
theorem leaf13_6 : check false plan13_6 ⟨823358652416,869059788800,217298501632,254745247744⟩ base13_6 = true := by
  decide +kernel

@[expose] def plan13_7 : Plan := (.curve 245)
theorem leaf13_7 : check false plan13_7 ⟨823358652416,869059788800,254745247744,292728864768⟩ base13_7 = true := by
  decide +kernel

@[expose] def plan13_8 : Plan := (.curve 246)
theorem leaf13_8 : check false plan13_8 ⟨823358652416,869059788800,292728864768,331383570432⟩ base13_8 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
