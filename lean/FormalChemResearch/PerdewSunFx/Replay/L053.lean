module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F029
public import FormalChemResearch.PerdewSunFx.Replay.F030

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan3_20 : Plan := (.curve 58)
theorem leaf3_20 : check false plan3_20 ⟨213339078656,283065188352,836914642944,894896701440⟩ base3_20 = true := by
  decide +kernel

@[expose] def plan3_21 : Plan := (.curve 59)
theorem leaf3_21 : check false plan3_21 ⟨213339078656,283065188352,894896701440,956032876544⟩ base3_21 = true := by
  decide +kernel

@[expose] def plan3_22 : Plan := (.curve 60)
theorem leaf3_22 : check false plan3_22 ⟨213339078656,283065188352,956032876544,1020725821440⟩ base3_22 = true := by
  decide +kernel

@[expose] def plan3_23 : Plan := (.curve 61)
theorem leaf3_23 : check false plan3_23 ⟨213339078656,283065188352,1020725821440,1089445298176⟩ base3_23 = true := by
  decide +kernel

@[expose] def plan3_24 : Plan := (.curve 62)
theorem leaf3_24 : check false plan3_24 ⟨213339078656,283065188352,1089445298176,1099511627776⟩ base3_24 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
