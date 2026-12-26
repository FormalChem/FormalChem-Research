module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F023
public import FormalChemResearch.PerdewSunFx.Replay.F024

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan2_44 : Plan := (.curve 43)
theorem leaf2_44 : check true plan2_44 ⟨142740553728,213339078656,781751156736,836914642944⟩ base2_44 = true := by
  decide +kernel

@[expose] def plan2_45 : Plan := (.curve 44)
theorem leaf2_45 : check true plan2_45 ⟨142740553728,213339078656,836914642944,894896701440⟩ base2_45 = true := by
  decide +kernel

@[expose] def plan2_46 : Plan := (.curve 45)
theorem leaf2_46 : check true plan2_46 ⟨142740553728,213339078656,894896701440,956032876544⟩ base2_46 = true := by
  decide +kernel

@[expose] def plan2_47 : Plan := (.curve 46)
theorem leaf2_47 : check true plan2_47 ⟨142740553728,213339078656,956032876544,1020725821440⟩ base2_47 = true := by
  decide +kernel

@[expose] def plan2_48 : Plan := (.curve 47)
theorem leaf2_48 : check true plan2_48 ⟨142740553728,213339078656,1020725821440,1089445298176⟩ base2_48 = true := by
  decide +kernel

@[expose] def plan2_49 : Plan := (.curve 48)
theorem leaf2_49 : check true plan2_49 ⟨142740553728,213339078656,1089445298176,1099511627776⟩ base2_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
