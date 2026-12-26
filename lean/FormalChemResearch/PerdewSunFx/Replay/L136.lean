module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F086
public import FormalChemResearch.PerdewSunFx.Replay.F087

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan10_47 : Plan := (.branch false (.curve 321) (.branch false (.branch true (.curve 703) (.curve 759)) (.branch true (.curve 721) (.curve 779))))
theorem leaf10_47 : check true plan10_47 ⟨666256801792,721755832320,956032876544,1020725821440⟩ base10_47 = true := by
  decide +kernel

@[expose] def plan10_48 : Plan := (.curve 207)
theorem leaf10_48 : check true plan10_48 ⟨666256801792,721755832320,1020725821440,1089445298176⟩ base10_48 = true := by
  decide +kernel

@[expose] def plan10_49 : Plan := (.curve 208)
theorem leaf10_49 : check true plan10_49 ⟨666256801792,721755832320,1089445298176,1099511627776⟩ base10_49 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
