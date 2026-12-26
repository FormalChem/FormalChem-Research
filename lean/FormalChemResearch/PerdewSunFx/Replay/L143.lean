module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F092
public import FormalChemResearch.PerdewSunFx.Replay.F093

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan11_20 : Plan := (.curve 222)
theorem leaf11_20 : check false plan11_20 ⟨721755832320,774167855104,836914642944,894896701440⟩ base11_20 = true := by
  decide +kernel

@[expose] def plan11_23 : Plan := (.curve 223)
theorem leaf11_23 : check false plan11_23 ⟨721755832320,774167855104,1020725821440,1089445298176⟩ base11_23 = true := by
  decide +kernel

@[expose] def plan11_24 : Plan := (.curve 224)
theorem leaf11_24 : check false plan11_24 ⟨721755832320,774167855104,1089445298176,1099511627776⟩ base11_24 = true := by
  decide +kernel

@[expose] def plan11_47 : Plan := (.branch false (.branch false (.branch true .plain (.curve 757)) .plain) .plain)
theorem leaf11_47 : check true plan11_47 ⟨721755832320,774167855104,956032876544,1020725821440⟩ base11_47 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
