module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F064
public import FormalChemResearch.PerdewSunFx.Replay.F065

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan7_44 : Plan := (.branch false (.branch true (.curve 501) (.curve 554)) (.branch true (.branch false (.curve 613) (.branch true (.curve 1005) (.curve 1113))) (.curve 566)))
theorem leaf7_44 : check true plan7_44 ⟨483854909440,547071459328,781751156736,836914642944⟩ base7_44 = true := by
  decide +kernel

@[expose] def plan7_45 : Plan := (.curve 147)
theorem leaf7_45 : check true plan7_45 ⟨483854909440,547071459328,836914642944,894896701440⟩ base7_45 = true := by
  decide +kernel

@[expose] def plan7_46 : Plan := (.curve 148)
theorem leaf7_46 : check true plan7_46 ⟨483854909440,547071459328,894896701440,956032876544⟩ base7_46 = true := by
  decide +kernel

@[expose] def plan7_47 : Plan := (.curve 149)
theorem leaf7_47 : check true plan7_47 ⟨483854909440,547071459328,956032876544,1020725821440⟩ base7_47 = true := by
  decide +kernel

@[expose] def plan7_48 : Plan := (.curve 150)
theorem leaf7_48 : check true plan7_48 ⟨483854909440,547071459328,1020725821440,1089445298176⟩ base7_48 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
