module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F031
public import FormalChemResearch.PerdewSunFx.Replay.F032

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan3_42 : Plan := (.branch false (.branch true (.curve 500) (.curve 550)) (.branch true (.curve 511) (.curve 561)))
theorem leaf3_42 : check true plan3_42 ⟨213339078656,283065188352,678604832768,729070698496⟩ base3_42 = true := by
  decide +kernel

@[expose] def plan3_43 : Plan := (.curve 63)
theorem leaf3_43 : check true plan3_43 ⟨213339078656,283065188352,729070698496,781751156736⟩ base3_43 = true := by
  decide +kernel

@[expose] def plan3_44 : Plan := (.curve 64)
theorem leaf3_44 : check true plan3_44 ⟨213339078656,283065188352,781751156736,836914642944⟩ base3_44 = true := by
  decide +kernel

@[expose] def plan3_45 : Plan := (.curve 65)
theorem leaf3_45 : check true plan3_45 ⟨213339078656,283065188352,836914642944,894896701440⟩ base3_45 = true := by
  decide +kernel

@[expose] def plan3_46 : Plan := (.curve 66)
theorem leaf3_46 : check true plan3_46 ⟨213339078656,283065188352,894896701440,956032876544⟩ base3_46 = true := by
  decide +kernel

@[expose] def plan3_47 : Plan := (.curve 67)
theorem leaf3_47 : check true plan3_47 ⟨213339078656,283065188352,956032876544,1020725821440⟩ base3_47 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
