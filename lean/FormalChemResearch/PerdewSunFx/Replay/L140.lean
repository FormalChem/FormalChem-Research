module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F088
public import FormalChemResearch.PerdewSunFx.Replay.F089

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan11_3 : Plan := (.branch true (.branch true (.branch false (.branch true (.curve 969) (.curve 1080)) (.curve 667)) (.curve 590)) (.curve 436))
theorem leaf11_3 : check false plan11_3 ⟨721755832320,774167855104,107575508992,143814295552⟩ base11_3 = true := by
  decide +kernel

@[expose] def plan11_4 : Plan := (.branch true (.curve 399) (.curve 437))
theorem leaf11_4 : check false plan11_4 ⟨721755832320,774167855104,143814295552,180388626432⟩ base11_4 = true := by
  decide +kernel

@[expose] def plan11_5 : Plan := (.curve 209)
theorem leaf11_5 : check false plan11_5 ⟨721755832320,774167855104,180388626432,217298501632⟩ base11_5 = true := by
  decide +kernel

@[expose] def plan11_6 : Plan := (.curve 210)
theorem leaf11_6 : check false plan11_6 ⟨721755832320,774167855104,217298501632,254745247744⟩ base11_6 = true := by
  decide +kernel

@[expose] def plan11_7 : Plan := (.curve 211)
theorem leaf11_7 : check false plan11_7 ⟨721755832320,774167855104,254745247744,292728864768⟩ base11_7 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
