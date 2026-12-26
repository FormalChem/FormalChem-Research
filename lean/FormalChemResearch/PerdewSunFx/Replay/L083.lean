module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F048
public import FormalChemResearch.PerdewSunFx.Replay.F049

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan5_43 : Plan := (.branch false (.curve 308) (.branch true (.curve 512) (.curve 563)))
theorem leaf5_43 : check true plan5_43 ⟨351583338496,418625093632,729070698496,781751156736⟩ base5_43 = true := by
  decide +kernel

@[expose] def plan5_44 : Plan := (.curve 105)
theorem leaf5_44 : check true plan5_44 ⟨351583338496,418625093632,781751156736,836914642944⟩ base5_44 = true := by
  decide +kernel

@[expose] def plan5_45 : Plan := (.curve 106)
theorem leaf5_45 : check true plan5_45 ⟨351583338496,418625093632,836914642944,894896701440⟩ base5_45 = true := by
  decide +kernel

@[expose] def plan5_46 : Plan := (.curve 107)
theorem leaf5_46 : check true plan5_46 ⟨351583338496,418625093632,894896701440,956032876544⟩ base5_46 = true := by
  decide +kernel

@[expose] def plan5_47 : Plan := (.curve 108)
theorem leaf5_47 : check true plan5_47 ⟨351583338496,418625093632,956032876544,1020725821440⟩ base5_47 = true := by
  decide +kernel

@[expose] def plan5_48 : Plan := (.curve 109)
theorem leaf5_48 : check true plan5_48 ⟨351583338496,418625093632,1020725821440,1089445298176⟩ base5_48 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
