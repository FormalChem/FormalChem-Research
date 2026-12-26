module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F014
public import FormalChemResearch.PerdewSunFx.Replay.F015

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan1_41 : Plan := (.branch true (.branch false (.branch true .plain (.branch false (.branch true (.curve 1437) .plain) (.curve 930))) (.curve 480)) (.curve 417))
theorem leaf1_41 : check true plan1_41 ⟨71538049024,142740553728,630152232960,678604832768⟩ base1_41 = true := by
  decide +kernel

@[expose] def plan1_42 : Plan := (.curve 25)
theorem leaf1_42 : check true plan1_42 ⟨71538049024,142740553728,678604832768,729070698496⟩ base1_42 = true := by
  decide +kernel

@[expose] def plan1_43 : Plan := (.curve 26)
theorem leaf1_43 : check true plan1_43 ⟨71538049024,142740553728,729070698496,781751156736⟩ base1_43 = true := by
  decide +kernel

@[expose] def plan1_44 : Plan := (.curve 27)
theorem leaf1_44 : check true plan1_44 ⟨71538049024,142740553728,781751156736,836914642944⟩ base1_44 = true := by
  decide +kernel

@[expose] def plan1_45 : Plan := (.curve 28)
theorem leaf1_45 : check true plan1_45 ⟨71538049024,142740553728,836914642944,894896701440⟩ base1_45 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
