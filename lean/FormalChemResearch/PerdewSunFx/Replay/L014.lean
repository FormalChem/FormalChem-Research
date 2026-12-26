module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F007
public import FormalChemResearch.PerdewSunFx.Replay.F008

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan0_48 : Plan := (.curve 16)
theorem leaf0_48 : check true plan0_48 ⟨0,71538049024,1020725821440,1089445298176⟩ base0_48 = true := by
  decide +kernel

@[expose] def plan0_49 : Plan := (.curve 17)
theorem leaf0_49 : check true plan0_49 ⟨0,71538049024,1089445298176,1099511627776⟩ base0_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
