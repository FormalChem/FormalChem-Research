module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F040
public import FormalChemResearch.PerdewSunFx.Replay.F041

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan4_43 : Plan := (.curve 85)
theorem leaf4_43 : check true plan4_43 ⟨283065188352,351583338496,729070698496,781751156736⟩ base4_43 = true := by
  decide +kernel

@[expose] def plan4_44 : Plan := (.curve 86)
theorem leaf4_44 : check true plan4_44 ⟨283065188352,351583338496,781751156736,836914642944⟩ base4_44 = true := by
  decide +kernel

@[expose] def plan4_45 : Plan := (.curve 87)
theorem leaf4_45 : check true plan4_45 ⟨283065188352,351583338496,836914642944,894896701440⟩ base4_45 = true := by
  decide +kernel

@[expose] def plan4_46 : Plan := (.curve 88)
theorem leaf4_46 : check true plan4_46 ⟨283065188352,351583338496,894896701440,956032876544⟩ base4_46 = true := by
  decide +kernel

@[expose] def plan4_47 : Plan := (.curve 89)
theorem leaf4_47 : check true plan4_47 ⟨283065188352,351583338496,956032876544,1020725821440⟩ base4_47 = true := by
  decide +kernel

@[expose] def plan4_48 : Plan := (.curve 90)
theorem leaf4_48 : check true plan4_48 ⟨283065188352,351583338496,1020725821440,1089445298176⟩ base4_48 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
