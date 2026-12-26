module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F062
public import FormalChemResearch.PerdewSunFx.Replay.F063
public import FormalChemResearch.PerdewSunFx.Replay.F064

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan7_19 : Plan := (.curve 141)
theorem leaf7_19 : check false plan7_19 ⟨483854909440,547071459328,781751156736,836914642944⟩ base7_19 = true := by
  decide +kernel

@[expose] def plan7_20 : Plan := (.curve 142)
theorem leaf7_20 : check false plan7_20 ⟨483854909440,547071459328,836914642944,894896701440⟩ base7_20 = true := by
  decide +kernel

@[expose] def plan7_21 : Plan := (.curve 143)
theorem leaf7_21 : check false plan7_21 ⟨483854909440,547071459328,894896701440,956032876544⟩ base7_21 = true := by
  decide +kernel

@[expose] def plan7_22 : Plan := (.curve 144)
theorem leaf7_22 : check false plan7_22 ⟨483854909440,547071459328,956032876544,1020725821440⟩ base7_22 = true := by
  decide +kernel

@[expose] def plan7_23 : Plan := (.curve 145)
theorem leaf7_23 : check false plan7_23 ⟨483854909440,547071459328,1020725821440,1089445298176⟩ base7_23 = true := by
  decide +kernel

@[expose] def plan7_24 : Plan := (.curve 146)
theorem leaf7_24 : check false plan7_24 ⟨483854909440,547071459328,1089445298176,1099511627776⟩ base7_24 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
