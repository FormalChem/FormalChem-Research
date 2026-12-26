module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F083
public import FormalChemResearch.PerdewSunFx.Replay.F084
public import FormalChemResearch.PerdewSunFx.Replay.F085

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan10_13 : Plan := (.curve 197)
theorem leaf10_13 : check false plan10_13 ⟨666256801792,721755832320,494726545408,538414415872⟩ base10_13 = true := by
  decide +kernel

@[expose] def plan10_14 : Plan := (.curve 198)
theorem leaf10_14 : check false plan10_14 ⟨666256801792,721755832320,538414415872,583511572480⟩ base10_14 = true := by
  decide +kernel

@[expose] def plan10_15 : Plan := (.curve 199)
theorem leaf10_15 : check false plan10_15 ⟨666256801792,721755832320,583511572480,630152232960⟩ base10_15 = true := by
  decide +kernel

@[expose] def plan10_16 : Plan := (.curve 200)
theorem leaf10_16 : check false plan10_16 ⟨666256801792,721755832320,630152232960,678604832768⟩ base10_16 = true := by
  decide +kernel

@[expose] def plan10_17 : Plan := (.curve 201)
theorem leaf10_17 : check false plan10_17 ⟨666256801792,721755832320,678604832768,729070698496⟩ base10_17 = true := by
  decide +kernel

@[expose] def plan10_18 : Plan := (.curve 202)
theorem leaf10_18 : check false plan10_18 ⟨666256801792,721755832320,729070698496,781751156736⟩ base10_18 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
