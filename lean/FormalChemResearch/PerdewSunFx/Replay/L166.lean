module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F111
public import FormalChemResearch.PerdewSunFx.Replay.F112

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan15_1 : Plan := (.branch true (.curve 401) (.curve 440))
theorem leaf15_1 : check false plan15_1 ⟨911069937664,949187772416,35769024512,71605157888⟩ base15_1 = true := by
  decide +kernel

@[expose] def plan15_2 : Plan := (.curve 270)
theorem leaf15_2 : check false plan15_2 ⟨911069937664,949187772416,71605157888,107575508992⟩ base15_2 = true := by
  decide +kernel

@[expose] def plan15_3 : Plan := (.curve 271)
theorem leaf15_3 : check false plan15_3 ⟨911069937664,949187772416,107575508992,143814295552⟩ base15_3 = true := by
  decide +kernel

@[expose] def plan15_4 : Plan := (.branch true (.branch false (.curve 464) (.curve 486)) (.curve 441))
theorem leaf15_4 : check false plan15_4 ⟨911069937664,949187772416,143814295552,180388626432⟩ base15_4 = true := by
  decide +kernel

@[expose] def plan15_5 : Plan := (.curve 272)
theorem leaf15_5 : check false plan15_5 ⟨911069937664,949187772416,180388626432,217298501632⟩ base15_5 = true := by
  decide +kernel

@[expose] def plan15_6 : Plan := (.curve 273)
theorem leaf15_6 : check false plan15_6 ⟨911069937664,949187772416,217298501632,254745247744⟩ base15_6 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
