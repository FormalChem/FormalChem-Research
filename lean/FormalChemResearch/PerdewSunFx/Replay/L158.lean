module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F105

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan13_21 : Plan := (.branch false (.branch false (.curve 450) (.curve 471)) (.curve 363))
theorem leaf13_21 : check false plan13_21 ⟨823358652416,869059788800,894896701440,956032876544⟩ base13_21 = true := by
  decide +kernel

@[expose] def plan13_22 : Plan := (.curve 257)
theorem leaf13_22 : check false plan13_22 ⟨823358652416,869059788800,956032876544,1020725821440⟩ base13_22 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
