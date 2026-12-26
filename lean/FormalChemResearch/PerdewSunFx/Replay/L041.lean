module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F022
public import FormalChemResearch.PerdewSunFx.Replay.F023

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan2_41 : Plan := (.branch false (.branch true (.branch true .plain (.curve 791)) (.curve 549)) (.branch true .plain (.branch false (.curve 635) (.branch true (.curve 1029) (.curve 1137)))))
theorem leaf2_41 : check true plan2_41 ⟨142740553728,213339078656,630152232960,678604832768⟩ base2_41 = true := by
  decide +kernel

@[expose] def plan2_42 : Plan := (.branch false (.curve 306) (.curve 341))
theorem leaf2_42 : check true plan2_42 ⟨142740553728,213339078656,678604832768,729070698496⟩ base2_42 = true := by
  decide +kernel

@[expose] def plan2_43 : Plan := (.curve 42)
theorem leaf2_43 : check true plan2_43 ⟨142740553728,213339078656,729070698496,781751156736⟩ base2_43 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
