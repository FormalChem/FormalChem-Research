module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F054
public import FormalChemResearch.PerdewSunFx.Replay.F055

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan6_19 : Plan := (.curve 120)
theorem leaf6_19 : check false plan6_19 ⟨418625093632,483854909440,781751156736,836914642944⟩ base6_19 = true := by
  decide +kernel

@[expose] def plan6_20 : Plan := (.curve 121)
theorem leaf6_20 : check false plan6_20 ⟨418625093632,483854909440,836914642944,894896701440⟩ base6_20 = true := by
  decide +kernel

@[expose] def plan6_21 : Plan := (.curve 122)
theorem leaf6_21 : check false plan6_21 ⟨418625093632,483854909440,894896701440,956032876544⟩ base6_21 = true := by
  decide +kernel

@[expose] def plan6_22 : Plan := (.curve 123)
theorem leaf6_22 : check false plan6_22 ⟨418625093632,483854909440,956032876544,1020725821440⟩ base6_22 = true := by
  decide +kernel

@[expose] def plan6_23 : Plan := (.curve 124)
theorem leaf6_23 : check false plan6_23 ⟨418625093632,483854909440,1020725821440,1089445298176⟩ base6_23 = true := by
  decide +kernel

@[expose] def plan6_24 : Plan := (.curve 125)
theorem leaf6_24 : check false plan6_24 ⟨418625093632,483854909440,1089445298176,1099511627776⟩ base6_24 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
