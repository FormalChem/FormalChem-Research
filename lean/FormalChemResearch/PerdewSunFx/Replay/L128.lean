module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F079
public import FormalChemResearch.PerdewSunFx.Replay.F080

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan9_47 : Plan := (.curve 187)
theorem leaf9_47 : check true plan9_47 ⟨607939198976,666256801792,956032876544,1020725821440⟩ base9_47 = true := by
  decide +kernel

@[expose] def plan9_48 : Plan := (.curve 188)
theorem leaf9_48 : check true plan9_48 ⟨607939198976,666256801792,1020725821440,1089445298176⟩ base9_48 = true := by
  decide +kernel

@[expose] def plan9_49 : Plan := (.curve 189)
theorem leaf9_49 : check true plan9_49 ⟨607939198976,666256801792,1089445298176,1099511627776⟩ base9_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
