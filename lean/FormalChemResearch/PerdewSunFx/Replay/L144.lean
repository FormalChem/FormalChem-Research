module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F093

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan11_48 : Plan := (.branch false (.branch false (.curve 448) (.branch true (.curve 718) .plain)) (.branch false (.branch true (.curve 704) (.curve 760)) (.curve 474)))
theorem leaf11_48 : check true plan11_48 ⟨721755832320,774167855104,1020725821440,1089445298176⟩ base11_48 = true := by
  decide +kernel

@[expose] def plan11_49 : Plan := (.branch false (.curve 323) (.curve 355))
theorem leaf11_49 : check true plan11_49 ⟨721755832320,774167855104,1089445298176,1099511627776⟩ base11_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
