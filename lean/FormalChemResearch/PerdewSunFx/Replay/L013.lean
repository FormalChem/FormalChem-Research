module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F006
public import FormalChemResearch.PerdewSunFx.Replay.F007

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan0_42 : Plan := (.branch true (.curve 376) (.curve 410))
theorem leaf0_42 : check true plan0_42 ⟨0,71538049024,678604832768,729070698496⟩ base0_42 = true := by
  decide +kernel

@[expose] def plan0_43 : Plan := (.curve 11)
theorem leaf0_43 : check true plan0_43 ⟨0,71538049024,729070698496,781751156736⟩ base0_43 = true := by
  decide +kernel

@[expose] def plan0_44 : Plan := (.curve 12)
theorem leaf0_44 : check true plan0_44 ⟨0,71538049024,781751156736,836914642944⟩ base0_44 = true := by
  decide +kernel

@[expose] def plan0_45 : Plan := (.curve 13)
theorem leaf0_45 : check true plan0_45 ⟨0,71538049024,836914642944,894896701440⟩ base0_45 = true := by
  decide +kernel

@[expose] def plan0_46 : Plan := (.curve 14)
theorem leaf0_46 : check true plan0_46 ⟨0,71538049024,894896701440,956032876544⟩ base0_46 = true := by
  decide +kernel

@[expose] def plan0_47 : Plan := (.curve 15)
theorem leaf0_47 : check true plan0_47 ⟨0,71538049024,956032876544,1020725821440⟩ base0_47 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
