module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F056
public import FormalChemResearch.PerdewSunFx.Replay.F057

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan6_45 : Plan := (.curve 127)
theorem leaf6_45 : check true plan6_45 ⟨418625093632,483854909440,836914642944,894896701440⟩ base6_45 = true := by
  decide +kernel

@[expose] def plan6_46 : Plan := (.curve 128)
theorem leaf6_46 : check true plan6_46 ⟨418625093632,483854909440,894896701440,956032876544⟩ base6_46 = true := by
  decide +kernel

@[expose] def plan6_47 : Plan := (.curve 129)
theorem leaf6_47 : check true plan6_47 ⟨418625093632,483854909440,956032876544,1020725821440⟩ base6_47 = true := by
  decide +kernel

@[expose] def plan6_48 : Plan := (.curve 130)
theorem leaf6_48 : check true plan6_48 ⟨418625093632,483854909440,1020725821440,1089445298176⟩ base6_48 = true := by
  decide +kernel

@[expose] def plan6_49 : Plan := (.curve 131)
theorem leaf6_49 : check true plan6_49 ⟨418625093632,483854909440,1089445298176,1099511627776⟩ base6_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
