module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F094
public import FormalChemResearch.PerdewSunFx.Replay.F095

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan12_3 : Plan := (.curve 225)
theorem leaf12_3 : check false plan12_3 ⟨774167855104,823358652416,107575508992,143814295552⟩ base12_3 = true := by
  decide +kernel

@[expose] def plan12_4 : Plan := (.curve 226)
theorem leaf12_4 : check false plan12_4 ⟨774167855104,823358652416,143814295552,180388626432⟩ base12_4 = true := by
  decide +kernel

@[expose] def plan12_5 : Plan := (.curve 227)
theorem leaf12_5 : check false plan12_5 ⟨774167855104,823358652416,180388626432,217298501632⟩ base12_5 = true := by
  decide +kernel

@[expose] def plan12_6 : Plan := (.curve 228)
theorem leaf12_6 : check false plan12_6 ⟨774167855104,823358652416,217298501632,254745247744⟩ base12_6 = true := by
  decide +kernel

@[expose] def plan12_7 : Plan := (.branch false (.curve 324) (.curve 356))
theorem leaf12_7 : check false plan12_7 ⟨774167855104,823358652416,254745247744,292728864768⟩ base12_7 = true := by
  decide +kernel

@[expose] def plan12_8 : Plan := (.curve 229)
theorem leaf12_8 : check false plan12_8 ⟨774167855104,823358652416,292728864768,331383570432⟩ base12_8 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
