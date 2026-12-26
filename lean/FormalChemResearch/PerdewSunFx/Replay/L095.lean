module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F056

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan6_43 : Plan := (.branch false (.branch true (.branch false (.curve 612) (.branch true (.curve 1004) .plain)) (.curve 553)) (.branch true (.branch false (.branch true (.curve 961) (.curve 1069)) (.branch true .plain (.curve 1112))) (.curve 564)))
theorem leaf6_43 : check true plan6_43 ⟨418625093632,483854909440,729070698496,781751156736⟩ base6_43 = true := by
  decide +kernel

@[expose] def plan6_44 : Plan := (.curve 126)
theorem leaf6_44 : check true plan6_44 ⟨418625093632,483854909440,781751156736,836914642944⟩ base6_44 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
