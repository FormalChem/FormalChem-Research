module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F015
public import FormalChemResearch.PerdewSunFx.Replay.F016

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan1_46 : Plan := (.curve 29)
theorem leaf1_46 : check true plan1_46 ⟨71538049024,142740553728,894896701440,956032876544⟩ base1_46 = true := by
  decide +kernel

@[expose] def plan1_47 : Plan := (.curve 30)
theorem leaf1_47 : check true plan1_47 ⟨71538049024,142740553728,956032876544,1020725821440⟩ base1_47 = true := by
  decide +kernel

@[expose] def plan1_48 : Plan := (.curve 31)
theorem leaf1_48 : check true plan1_48 ⟨71538049024,142740553728,1020725821440,1089445298176⟩ base1_48 = true := by
  decide +kernel

@[expose] def plan1_49 : Plan := (.curve 32)
theorem leaf1_49 : check true plan1_49 ⟨71538049024,142740553728,1089445298176,1099511627776⟩ base1_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
