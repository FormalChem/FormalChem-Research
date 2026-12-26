module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F089
public import FormalChemResearch.PerdewSunFx.Replay.F090

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan11_8 : Plan := (.branch false (.curve 322) (.branch true (.curve 514) (.curve 570)))
theorem leaf11_8 : check false plan11_8 ⟨721755832320,774167855104,292728864768,331383570432⟩ base11_8 = true := by
  decide +kernel

@[expose] def plan11_9 : Plan := (.curve 212)
theorem leaf11_9 : check false plan11_9 ⟨721755832320,774167855104,331383570432,370776473600⟩ base11_9 = true := by
  decide +kernel

@[expose] def plan11_10 : Plan := (.branch false (.pay 2965236514) (.curve 354))
theorem leaf11_10 : check false plan11_10 ⟨721755832320,774167855104,370776473600,411041792000⟩ base11_10 = true := by
  decide +kernel

@[expose] def plan11_11 : Plan := (.curve 213)
theorem leaf11_11 : check false plan11_11 ⟨721755832320,774167855104,411041792000,452313743360⟩ base11_11 = true := by
  decide +kernel

@[expose] def plan11_12 : Plan := (.curve 214)
theorem leaf11_12 : check false plan11_12 ⟨721755832320,774167855104,452313743360,494726545408⟩ base11_12 = true := by
  decide +kernel

@[expose] def plan11_13 : Plan := (.curve 215)
theorem leaf11_13 : check false plan11_13 ⟨721755832320,774167855104,494726545408,538414415872⟩ base11_13 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
