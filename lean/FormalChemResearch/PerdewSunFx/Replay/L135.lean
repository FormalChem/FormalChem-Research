module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F085
public import FormalChemResearch.PerdewSunFx.Replay.F086

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan10_19 : Plan := (.curve 203)
theorem leaf10_19 : check false plan10_19 ⟨666256801792,721755832320,781751156736,836914642944⟩ base10_19 = true := by
  decide +kernel

@[expose] def plan10_20 : Plan := (.curve 204)
theorem leaf10_20 : check false plan10_20 ⟨666256801792,721755832320,836914642944,894896701440⟩ base10_20 = true := by
  decide +kernel

@[expose] def plan10_21 : Plan := (.curve 205)
theorem leaf10_21 : check false plan10_21 ⟨666256801792,721755832320,894896701440,956032876544⟩ base10_21 = true := by
  decide +kernel

@[expose] def plan10_22 : Plan := (.curve 206)
theorem leaf10_22 : check false plan10_22 ⟨666256801792,721755832320,956032876544,1020725821440⟩ base10_22 = true := by
  decide +kernel

@[expose] def plan10_46 : Plan := (.branch false (.branch false (.branch true (.curve 701) (.curve 756)) (.branch true .plain (.curve 776))) (.curve 353))
theorem leaf10_46 : check true plan10_46 ⟨666256801792,721755832320,894896701440,956032876544⟩ base10_46 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
