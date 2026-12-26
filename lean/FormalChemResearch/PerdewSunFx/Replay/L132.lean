module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F081
public import FormalChemResearch.PerdewSunFx.Replay.F082

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan10_3 : Plan := (.branch true (.branch true (.curve 525) (.curve 589)) (.branch false (.branch true (.branch true (.branch false (.curve 1226) (.curve 1343)) (.curve 1160)) (.curve 774)) (.curve 494)))
theorem leaf10_3 : check false plan10_3 ⟨666256801792,721755832320,107575508992,143814295552⟩ base10_3 = true := by
  decide +kernel

@[expose] def plan10_4 : Plan := (.curve 190)
theorem leaf10_4 : check false plan10_4 ⟨666256801792,721755832320,143814295552,180388626432⟩ base10_4 = true := by
  decide +kernel

@[expose] def plan10_5 : Plan := (.curve 191)
theorem leaf10_5 : check false plan10_5 ⟨666256801792,721755832320,180388626432,217298501632⟩ base10_5 = true := by
  decide +kernel

@[expose] def plan10_6 : Plan := (.curve 192)
theorem leaf10_6 : check false plan10_6 ⟨666256801792,721755832320,217298501632,254745247744⟩ base10_6 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
