module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F106
public import FormalChemResearch.PerdewSunFx.Replay.F107

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan14_2 : Plan := (.curve 258)
theorem leaf14_2 : check false plan14_2 ⟨869059788800,911069937664,71605157888,107575508992⟩ base14_2 = true := by
  decide +kernel

@[expose] def plan14_3 : Plan := (.curve 259)
theorem leaf14_3 : check false plan14_3 ⟨869059788800,911069937664,107575508992,143814295552⟩ base14_3 = true := by
  decide +kernel

@[expose] def plan14_4 : Plan := (.curve 260)
theorem leaf14_4 : check false plan14_4 ⟨869059788800,911069937664,143814295552,180388626432⟩ base14_4 = true := by
  decide +kernel

@[expose] def plan14_5 : Plan := (.branch false (.branch true (.curve 506) (.curve 558)) (.curve 364))
theorem leaf14_5 : check false plan14_5 ⟨869059788800,911069937664,180388626432,217298501632⟩ base14_5 = true := by
  decide +kernel

@[expose] def plan14_6 : Plan := (.curve 261)
theorem leaf14_6 : check false plan14_6 ⟨869059788800,911069937664,217298501632,254745247744⟩ base14_6 = true := by
  decide +kernel

@[expose] def plan14_7 : Plan := (.branch false (.curve 328) (.curve 365))
theorem leaf14_7 : check false plan14_7 ⟨869059788800,911069937664,254745247744,292728864768⟩ base14_7 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
